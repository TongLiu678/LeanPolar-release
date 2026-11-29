module

public import LeanPolar.Mueller.OperationalPhysicality

/-!
# Named layers of Mueller representability

`CovarianceAdmissible` is a fixed coordinate-cone predicate.  The earlier
ensemble file already contains both directions needed for the corresponding
finite-Jones representability statement, but the statement was only exposed
through helper theorems.  This module gives that layer a public name and keeps
it separate from the stronger finite-passive operational witness.

The resulting equivalence is deliberately narrow:

`covariance representable <-> covariance admissible`.

It is not a classification of all laboratory Mueller matrices, and it does
not silently add passivity, reciprocity, gain bounds, or device realization.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

/-- A Mueller matrix has a four-term finite Jones-ensemble representation in
the convention-fixed covariance interface. -/
def CovarianceRepresentable (M : MuellerMatrix) : Prop :=
  ∃ K : JonesEnsemble, inducedMueller K = M

theorem covarianceRepresentable_of_ensemble
    {M : MuellerMatrix} {K : JonesEnsemble}
    (hK : inducedMueller K = M) :
    CovarianceRepresentable M :=
  ⟨K, hK⟩

theorem covarianceRepresentable_of_admissible
    {M : MuellerMatrix} (hM : M.CovarianceAdmissible) :
    CovarianceRepresentable M :=
  exists_ensemble_of_covarianceAdmissible M hM

theorem covarianceAdmissible_of_representable
    {M : MuellerMatrix} (hM : CovarianceRepresentable M) :
    M.CovarianceAdmissible := by
  rcases hM with ⟨K, rfl⟩
  exact inducedMueller_covarianceAdmissible K

/-- Exact equivalence for the repository's finite covariance cone. -/
theorem covarianceRepresentable_iff_covarianceAdmissible
    (M : MuellerMatrix) :
    CovarianceRepresentable M ↔ M.CovarianceAdmissible := by
  constructor
  · exact covarianceAdmissible_of_representable
  · exact covarianceRepresentable_of_admissible

/-- A finite passive operational witness is stronger than covariance
representability: it additionally supplies nonnegative sub-normalized weights,
passive Jones members, a CP action, and a trace bound. -/
theorem finiteOperationallyPhysical_implies_covarianceRepresentable
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    CovarianceRepresentable M :=
  covarianceRepresentable_of_admissible
    (FiniteOperationallyPhysical.covarianceAdmissible hM)

end MuellerEnsemble
end LeanPolar
