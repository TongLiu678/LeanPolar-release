module

public import LeanPolar.Mueller.FiniteWeightedReduction

/-! Compile-time checks for the arbitrary-cardinality weighted reverse bridge. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

noncomputable section

example (w : FiniteEnsembleWeights 0) (K : KrausFamily 0) (C : Coherency) :
    weightedKrausAct w K C = 0 := by
  simp [weightedKrausAct]

example (w : FiniteEnsembleWeights 0) (K : KrausFamily 0) :
    weightedGenericInducedMueller w K = 0 := by
  simp [weightedGenericInducedMueller]

example (w : FiniteEnsembleWeights 7) (K : KrausFamily 7)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = weightedGenericInducedMueller w K ∧
      ∀ s : Stokes,
        krausAct K4 s.toCoherency = weightedKrausAct w K s.toCoherency := by
  exact weightedGenericInducedMueller_four_term_reduction w K hw

example {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (C : Coherency) (hw : ∀ i, 0 ≤ w i) :
    krausAct (sqrtWeightedKraus w K) C =
      weightedKrausAct w K C := by
  exact actCoherency_sqrtWeightedKraus w K C hw

example {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (hw : ∀ i, 0 ≤ w i) :
    weightedGenericInducedMueller w K |>.CovarianceAdmissible := by
  exact weightedGenericInducedMueller_covarianceAdmissible w K hw

example (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (r : ℕ) (w : FiniteEnsembleWeights r) (K : KrausFamily r),
        (∀ i, 0 ≤ w i) ∧ weightedGenericInducedMueller w K = M := by
  exact covarianceAdmissible_iff_exists_weighted_finite_ensemble M

example (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (r : ℕ) (w : FiniteEnsembleWeights r) (K : KrausFamily r),
        (∀ i, 0 ≤ w i) ∧
          weightedGenericInducedMueller w K = M ∧
          ∀ s : Stokes,
            (M.act s).toCoherency =
              weightedKrausAct w K s.toCoherency := by
  exact covarianceAdmissible_iff_exists_weighted_finite_ensemble_action M

end
end Examples
end LeanPolar
