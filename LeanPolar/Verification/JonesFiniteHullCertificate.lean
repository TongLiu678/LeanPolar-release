module

public import LeanPolar.Mueller.Ensemble
public import LeanPolar.Verification.FiniteHullCertificate

/-!
# Finite Jones-family certificates for the Mueller covariance cone

This module is the smallest executable bridge from a finite Jones uncertainty
family to the existing Paper-A cone kernel.  A vertex is a Jones matrix; its
selected state is the induced Mueller matrix.  The common cone is deliberately
the repository's narrow `CovarianceAdmissible` cone.  The result does not
claim passivity, reciprocity, gain bounds, laboratory calibration, or complete
Mueller physical realizability.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-! ## Jones vertices as common-cone certificates -/

/-- A Jones vertex is accepted when it is a well-typed exact Jones matrix.  The
point-side proof below supplies the substantive covariance-cone soundness. -/
def jonesVertexCertificateDecision :
    ConeCertificateDecision JonesMat JonesMat where
  payload := id
  Valid := fun _ => True
  validDecidable := fun _ => inferInstance
  enclosureDecision :=
    { Safe := fun _ => True
      safeDecidable := fun _ => inferInstance }

/-- Proof-side enclosure semantics for a Jones vertex. -/
noncomputable def jonesVertexEnclosure :
    ConeEnclosureSpec MuellerMatrix JonesMat
      jonesVertexCertificateDecision.enclosureDecision where
  cone := muellerCovarianceAdmissibleCone
  Contains := fun (J : JonesMat) (M : MuellerMatrix) =>
    M = LeanPolar.inducedMueller J
  safe_sound := by
    intro J M _hSafe hContains
    rcases hContains with rfl
    rw [mem_muellerCovarianceAdmissibleCone]
    exact LeanPolar.inducedMueller_covarianceAdmissible J

/-- Complete non-vacuous point certificate semantics for a Jones vertex. -/
noncomputable def jonesVertexCertificateSpec :
    ConeCertificateSpec MuellerMatrix JonesMat JonesMat
      jonesVertexCertificateDecision where
  enclosure := jonesVertexEnclosure
  valid_safe := by
    intro J _hValid
    exact True.intro
  valid_nonempty := by
    intro J _hValid
    exact ⟨LeanPolar.inducedMueller J, rfl⟩

/-- Proof-side point semantics for a Jones vertex. -/
noncomputable def jonesVertexPointSpec :
    ConeCertificatePointSpec MuellerMatrix JonesMat JonesMat
      jonesVertexCertificateDecision where
  certificateSpec := jonesVertexCertificateSpec
  point := fun J => LeanPolar.inducedMueller J
  point_contains := by
    intro J _hValid
    rfl

@[simp] theorem jonesVertexPointSpec_cone :
    jonesVertexPointSpec.certificateSpec.enclosure.cone =
      muellerCovarianceAdmissibleCone := rfl

/-- Common finite-hull checker specialized to a finite Jones family. -/
def jonesFiniteHullCertificateDecision :
    ConeCertificateDecision
      (FiniteHullCertificate JonesMat)
      (FiniteHullCertificate JonesMat) :=
  finiteHullConeCertificateDecision jonesVertexCertificateDecision

noncomputable def jonesFiniteHullCertificateSpec :
    ConeCertificateSpec MuellerMatrix
      (FiniteHullCertificate JonesMat)
      (FiniteHullCertificate JonesMat)
      jonesFiniteHullCertificateDecision :=
  finiteHullConeCertificateSpec jonesVertexPointSpec

def jonesFiniteHullCertificateCheck
    (certificate : FiniteHullCertificate JonesMat) : Bool :=
  FiniteHullCertificateChecker.check
    jonesVertexCertificateDecision certificate

theorem jonesFiniteHullCertificateCheck_of_nonempty
    (certificate : FiniteHullCertificate JonesMat)
    (hLength : 0 < certificate.vertices.length) :
    jonesFiniteHullCertificateCheck certificate = true := by
  change FiniteHullCertificateChecker.check
    jonesVertexCertificateDecision certificate = true
  apply (FiniteHullCertificateChecker.check_eq_true_iff).2
  refine ⟨hLength, ?_⟩
  change List.Forall (fun _ : JonesMat => True) certificate.vertices
  apply (List.forall_iff_forall_mem).2
  intro _vertex _hVertex
  exact True.intro

theorem jonesFiniteHullCertificate_check_nonempty_and_covariance
    {certificate : FiniteHullCertificate JonesMat}
    (hCheck : jonesFiniteHullCertificateCheck certificate = true) :
    (convexHull ℝ
        (certificate.vertexSet jonesVertexPointSpec)).Nonempty ∧
      convexHull ℝ
          (certificate.vertexSet jonesVertexPointSpec) ⊆
        muellerCovarianceAdmissibleCone := by
  have h := FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone
    jonesVertexPointSpec hCheck
  simpa only [jonesVertexPointSpec_cone] using h

end Verification

end LeanPolar
