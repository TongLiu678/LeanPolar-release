module

public import LeanPolar.Mueller.Passivity

/-!
# Regression checks for the weighted Mueller passivity layer

These examples keep three claims separate: weighted covariance-PSD
admissibility, Jones-level passivity, and the explicit sub-normalized
intensity bound.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedInducedMueller w K).CovarianceAdmissible := by
  exact weightedInducedMueller_covarianceAdmissible w K hw

example (w : EnsembleWeights) (K : JonesEnsemble) (psi : JonesVec)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : IsPassiveEnsemble K) :
    weightedEnsembleIntensity w K psi ≤ JonesVec.intensity psi := by
  exact weightedEnsembleIntensity_le w K psi hw_nonneg hw_total hK

example (K : JonesEnsemble) (psi : JonesVec) :
    weightedEnsembleIntensity (fun _ => 0) K psi = 0 := by
  exact zeroWeights_weightedEnsembleIntensity K psi

end Examples
end LeanPolar
