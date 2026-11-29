module

public import LeanPolar.Mueller.ReciprocalPhysicality

/-!
# Regression checks for the strict Mueller physicality layers

The same finite Jones family can be a valid covariance/CP witness while
containing an active gain element.  This file is intentionally written first
as the red test for the layer-separation theorem.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example : ∃ K : JonesEnsemble,
    KrausCompletelyPositive K ∧ ¬ IsPassiveEnsemble K := by
  exact cp_does_not_imply_passivity_at_jones_layer

example : ∃ K : JonesEnsemble,
    (MuellerEnsemble.inducedMueller K).CovarianceAdmissible ∧
      ¬ IsPassiveEnsemble K := by
  exact covariance_does_not_imply_passivity_at_jones_layer

example : ¬ KrausContraction activeGainEnsemble := by
  exact activeGainEnsemble_is_not_contractive

example : IsReciprocalKrausFamily activeGainEnsemble := by
  exact activeGainEnsemble_is_reciprocal

example : ∃ K : JonesEnsemble,
    IsReciprocalKrausFamily K ∧ ¬ KrausContraction K := by
  exact reciprocal_does_not_imply_contraction_at_jones_layer

end Examples
end LeanPolar
