module

public import LeanPolar.Mueller.WeightedSqrtReduction

/-!
# Compile-time checks for square-root normalization

These examples keep the weighted and unit-weighted representations tied at
the action level, not merely by covariance positivity.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    MuellerEnsemble.inducedMueller (sqrtWeightedEnsemble w K) =
      weightedInducedMueller w K := by
  exact sqrtWeightedEnsemble_inducedMueller_eq_weighted w K hw

example (w : EnsembleWeights) (K : JonesEnsemble)
    (C : Coherency) (hw : ∀ i, 0 ≤ w i) :
    krausAct (sqrtWeightedEnsemble w K) C =
      weightedActCoherency w K C := by
  exact sqrtWeightedEnsemble_actCoherency_eq_weighted w K C hw

example (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ K : JonesEnsemble, MuellerEnsemble.inducedMueller K = M := by
  exact covarianceAdmissible_iff_exists_unit_weight_four_term M

end Examples
end LeanPolar

