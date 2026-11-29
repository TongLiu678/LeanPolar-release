module

public import LeanPolar.Examples.FiniteHullMuellerSeparation
public import LeanPolar.Verification.ConeCertificatePullback
public import LeanPolar.Verification.UnitBoxFiniteHull
public meta import LeanPolar.Examples.FiniteHullMuellerSeparation

/-!
# End-to-end unit-box Mueller corner certificate

This module closes the Task 13B adapter chain on the exact one-parameter
QWP-derived separation fixture:

`[0,1] parameter -> two Boolean corners -> pulled-back Mueller point checks ->
finite-hull checker -> whole-family covariance admissibility`.

The general `2 ^ n` mathematics is valid for every finite `n`; the proof-side
instance metadata below records the frozen operational cap `n <= 8` and the
actual one-parameter/two-corner instance.  This remains a synthetic exact
covariance-PSD claim, not passivity or device realizability.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace UnitBoxMuellerCertificateChecks

open FiniteHullMuellerSeparation
open NormalizedUnitBox

/-- Exact checked Mueller certificate selected by each Boolean corner. -/
def qwpUnitBoxCornerCertificate (corner : Corner 1) :
    MuellerIntervalLDLHCertificate :=
  qwpSmallFloorCertificate (corner 0)

/-- The existing Mueller decision reindexed by exact unit-box corners. -/
def qwpUnitBoxDecision :
    ConeCertificateDecision (Corner 1) MuellerIntervalLDLHCertificate :=
  muellerIntervalLDLHConeCertificateDecision.comap
    qwpUnitBoxCornerCertificate

/-- The existing deterministic Mueller point semantics reindexed by corners. -/
noncomputable def qwpUnitBoxPointSpec :
    ConeCertificatePointSpec MuellerMatrix (Corner 1)
      MuellerIntervalLDLHCertificate qwpUnitBoxDecision :=
  muellerIntervalLDLHCertificatePointSpec.comap
    qwpUnitBoxCornerCertificate

/-- Frozen proof-side instance metadata: one shared parameter, cap eight,
two corners. -/
def qwpUnitBoxMetadata : EnumerationMetadata 1 :=
  ⟨by norm_num⟩

example : qwpUnitBoxMetadata.parameterCount = 1 := rfl
example : qwpUnitBoxMetadata.parameterCap = 8 := rfl
example : qwpUnitBoxMetadata.vertexCount = 2 := rfl

/-- Both exact Boolean corners select an accepted strict Mueller point
certificate. -/
theorem qwpUnitBoxCorner_valid (corner : Corner 1) :
    qwpUnitBoxDecision.Valid corner := by
  change MuellerIntervalLDLHCertificate.Valid
    (qwpSmallFloorCertificate (corner 0))
  cases hCorner : corner 0 <;> native_decide

/-- The proof-side exact corner list is nonempty and every reindexed vertex is
accepted by the existing Mueller checker semantics. -/
theorem qwpUnitBoxHull_valid :
    (cornerHullCertificate 1).Valid qwpUnitBoxDecision := by
  constructor
  · rw [cornerHullCertificate_vertices_length, corner_count_eq_pow_two]
    norm_num
  · rw [List.forall_iff_forall_mem]
    intro corner _
    exact qwpUnitBoxCorner_valid corner

/-- The common finite-hull checker accepts the exact two-corner proof-side
instance.

The equality is proved from its checked validity theorem; no attempt is made
to execute the proof-side noncomputable corner ordering.  Generated artifacts
must serialize their explicit corner list. -/
theorem qwpUnitBox_checker_accepts :
    FiniteHullCertificateChecker.check qwpUnitBoxDecision
      (cornerHullCertificate 1) = true :=
  FiniteHullCertificateChecker.check_eq_true_iff.mpr qwpUnitBoxHull_valid

/-- Every normalized parameter value is covariance admissible through the
common finite-hull cone specification. -/
theorem qwpUnitBoxFamily_all_covarianceAdmissible :
    ∀ parameter,
      (barycentricFamily 1).point qwpUnitBoxPointSpec parameter ∈
        muellerCovarianceAdmissibleCone := by
  intro parameter
  exact (barycentricCoordinates parameter).point_mem_cone_of_check
    qwpUnitBoxPointSpec qwpUnitBox_checker_accepts

/-- The affine base is the `false` corner. -/
noncomputable def qwpUnitBoxBase : MuellerMatrix :=
  muellerIntervalLDLHCertificatePointSpec.point
    (qwpSmallFloorCertificate false)

/-- The sole affine direction joins the `false` corner to the `true` corner. -/
noncomputable def qwpUnitBoxDirection : Fin 1 → MuellerMatrix :=
  fun _ =>
    muellerIntervalLDLHCertificatePointSpec.point
        (qwpSmallFloorCertificate true) -
      qwpUnitBoxBase

/-- The pulled-back exact vertices are the Boolean corners of the stated
one-dimensional affine Mueller family. -/
theorem qwpUnitBoxCornerPoint_eq_affineCorner (corner : Corner 1) :
    qwpUnitBoxPointSpec.point corner =
      cornerPoint qwpUnitBoxBase qwpUnitBoxDirection corner := by
  cases hCorner : corner 0 <;>
    simp [qwpUnitBoxPointSpec, qwpUnitBoxCornerCertificate,
      qwpUnitBoxBase, qwpUnitBoxDirection, cornerPoint,
      hCorner]

/-- The exact unit-box barycentric evaluation equals the intended affine
Mueller family, rather than merely some parameterized point in the hull. -/
theorem qwpUnitBoxFamily_point_eq_affine (parameter : Parameter 1) :
    (barycentricFamily 1).point qwpUnitBoxPointSpec parameter =
      qwpUnitBoxBase +
        (parameter 0 : ℝ) • qwpUnitBoxDirection 0 := by
  simpa [Fin.sum_univ_succ] using
    (barycentricFamily_point_eq_affine qwpUnitBoxPointSpec
      qwpUnitBoxBase qwpUnitBoxDirection
      qwpUnitBoxCornerPoint_eq_affineCorner parameter)

/-- The generic unit-box hull is contained in the same coordinatewise box as
the explicit separation fixture. -/
theorem qwpUnitBoxHull_subset_axisAlignedBox :
    convexHull ℝ
        ((cornerHullCertificate 1).vertexSet qwpUnitBoxPointSpec) ⊆
      axisAlignedBoxSet := by
  apply convexHull_min
  · intro state hState
    rcases hState with ⟨corner, _, rfl⟩
    exact qwpSmallFloorPoint_mem_axisAlignedBox (corner 0)
  · exact axisAlignedBoxSet_convex

/-- Paper-facing adapter closure: the exact proof-side `n = 1`, `2 ^ n = 2`
corner instance is accepted; every parameter value is in the covariance cone;
its hull stays inside the widened coordinate box, while that box has an
explicit inadmissible member. -/
theorem qwpUnitBox_end_to_end_separation :
    qwpUnitBoxMetadata.parameterCount = 1 ∧
      qwpUnitBoxMetadata.parameterCap = 8 ∧
      qwpUnitBoxMetadata.vertexCount = 2 ∧
      FiniteHullCertificateChecker.check qwpUnitBoxDecision
        (cornerHullCertificate 1) = true ∧
      (∀ parameter,
        (barycentricFamily 1).point qwpUnitBoxPointSpec parameter ∈
          muellerCovarianceAdmissibleCone) ∧
      convexHull ℝ
          ((cornerHullCertificate 1).vertexSet qwpUnitBoxPointSpec) ⊆
        axisAlignedBoxSet ∧
      ∃ state,
        state ∈ axisAlignedBoxSet ∧
          state ∉ muellerCovarianceAdmissibleCone := by
  exact ⟨rfl, rfl, rfl, qwpUnitBox_checker_accepts,
    qwpUnitBoxFamily_all_covarianceAdmissible,
    qwpUnitBoxHull_subset_axisAlignedBox,
    badIndependentSigns, badIndependentSigns_mem_axisAlignedBox,
    badIndependentSigns_not_mem_covarianceAdmissibleCone⟩

end UnitBoxMuellerCertificateChecks

end Verification

end LeanPolar
