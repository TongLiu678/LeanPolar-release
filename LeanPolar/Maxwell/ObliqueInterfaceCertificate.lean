module

public import LeanPolar.Maxwell.ObliqueJonesInterface
public import LeanPolar.Verification.JonesFiniteHullCertificate

/-!
# Oblique-interface Jones families as Mueller certificate inputs

The two TE/TM Jones operators supplied by the oblique Fresnel interface form a
small, explicit finite uncertainty family.  The common finite-hull checker
proves that every convex combination of their induced Mueller states lies in
the repository's covariance-PSD cone.  This is a physical-source bridge for
the certificate line, not a claim that the interval box is a complete model of
an instrument or that covariance admissibility is full Mueller physicality.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

namespace ObliqueInterface

open LeanPolar.Verification

/-- The reflected and transmitted Jones operators are the two explicit
vertices of the interface family. -/
def obliqueInterfaceJonesHull
    (data : ObliqueSnellData) : FiniteHullCertificate JonesMat :=
  ⟨[jonesReflection data, jonesTransmission data]⟩

theorem obliqueInterfaceJonesHull_check
    (data : ObliqueSnellData) :
    jonesFiniteHullCertificateCheck
      (obliqueInterfaceJonesHull data) = true := by
  apply jonesFiniteHullCertificateCheck_of_nonempty
  simp [obliqueInterfaceJonesHull]

theorem obliqueInterfaceJonesHull_nonempty_and_covariance
    (data : ObliqueSnellData) :
    (convexHull ℝ
        ((obliqueInterfaceJonesHull data).vertexSet
          jonesVertexPointSpec)).Nonempty ∧
      convexHull ℝ
          ((obliqueInterfaceJonesHull data).vertexSet
            jonesVertexPointSpec) ⊆
        muellerCovarianceAdmissibleCone := by
  exact jonesFiniteHullCertificate_check_nonempty_and_covariance
    (obliqueInterfaceJonesHull_check data)

/-- A two-branch Jones ensemble combines the same interface vertices through
the existing deterministic-to-ensemble Mueller construction. -/
def obliqueInterfaceJonesEnsemble
    (data : ObliqueSnellData) : MuellerEnsemble.JonesEnsemble :=
  MuellerEnsemble.twoJonesEnsemble
    (jonesReflection data) (jonesTransmission data)

def obliqueInterfaceEnsembleMueller
    (data : ObliqueSnellData) : MuellerMatrix :=
  MuellerEnsemble.inducedMueller (obliqueInterfaceJonesEnsemble data)

theorem obliqueInterfaceEnsembleMueller_covarianceAdmissible
    (data : ObliqueSnellData) :
    (obliqueInterfaceEnsembleMueller data).CovarianceAdmissible := by
  exact MuellerEnsemble.inducedMueller_covarianceAdmissible _

theorem obliqueInterfaceEnsembleMueller_coherency_eq_sum_scaled_gram
    (data : ObliqueSnellData) :
    muellerToCoherency (obliqueInterfaceEnsembleMueller data) =
      ∑ i,
        (1 / 2 : ℝ) •
          (JonesMat.rowMajorVectorized
              (obliqueInterfaceJonesEnsemble data i) *
            (JonesMat.rowMajorVectorized
              (obliqueInterfaceJonesEnsemble data i)).conjTranspose) := by
  exact MuellerEnsemble.covariance_eq_sum_scaled_gram _

end ObliqueInterface

end
end MaxwellBridge
end LeanPolar
