module

public import LeanPolar.Mueller.CovarianceJonesWitness

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

/-! Compile-time checks for the explicit reverse covariance witness API. -/

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    Nonempty (CovarianceFactorWitness M) := by
  exact covarianceFactorWitness_iff_covarianceAdmissible M |>.mpr hM

example {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    MuellerEnsemble.inducedMueller w.toEnsemble = M := by
  exact inducedMueller_toEnsemble_eq w

example (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ V : ComplexMatrix4,
        muellerToCoherency M =
            (1 / 2 : ℝ) • (V * V.conjTranspose) ∧
          MuellerEnsemble.inducedMueller
            (MuellerEnsemble.ensembleFromFactor V) = M := by
  exact covarianceAdmissible_iff_exists_factor_ensemble M

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    KrausMuellerRepresentable M := by
  exact covarianceFactorWitness_toKraus
    (CovarianceFactorWitness.ofAdmissible M hM)

example (K : JonesEnsemble) :
    Nonempty (CovarianceFactorWitness (MuellerEnsemble.inducedMueller K)) := by
  exact ensemble_covarianceFactorWitness K

example {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    ∃ weights K,
      (∀ i, 0 ≤ weights i) ∧
        muellerToCoherency M = weightedEnsembleChoi weights K := by
  exact covarianceFactorWitness_weightedChoi_representation w

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ weights K,
      (∀ i, 0 ≤ weights i) ∧
        muellerToCoherency M = weightedEnsembleChoi weights K := by
  exact weightedChoiRepresentable_iff_covarianceAdmissible M |>.mpr hM

example {M : MuellerMatrix} (weights : EnsembleWeights)
    (K : JonesEnsemble)
    (hM : muellerToCoherency M = weightedEnsembleChoi weights K) :
    M = weightedInducedMueller weights K := by
  exact weightedChoi_reconstructs_weightedInducedMueller weights K hM

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ K : KrausFamily 4,
      genericInducedMueller K = M ∧
        ∀ s : Stokes,
          (M.act s).toCoherency = krausAct K s.toCoherency := by
  exact covarianceAdmissible_iff_exists_four_term_kraus_action M |>.mp hM

example (M : MuellerMatrix)
    (hM : ∃ K : KrausFamily 4,
      genericInducedMueller K = M ∧
        ∀ s : Stokes,
          (M.act s).toCoherency = krausAct K s.toCoherency) :
    M.CovarianceAdmissible := by
  exact covarianceAdmissible_iff_exists_four_term_kraus_action M |>.mpr hM


example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ (w : EnsembleWeights) (K : JonesEnsemble),
      (∀ i, 0 ≤ w i) ∧ weightedInducedMueller w K = M := by
  exact covarianceAdmissible_iff_exists_weighted_ensemble M |>.mp hM

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ (w : EnsembleWeights) (K : JonesEnsemble),
      (∀ i, 0 ≤ w i) ∧
        weightedInducedMueller w K = M ∧
        ∀ s : Stokes,
          (M.act s).toCoherency =
            weightedActCoherency w K s.toCoherency := by
  exact covarianceAdmissible_iff_exists_weighted_ensemble_action M |>.mp hM

end Examples
end LeanPolar
