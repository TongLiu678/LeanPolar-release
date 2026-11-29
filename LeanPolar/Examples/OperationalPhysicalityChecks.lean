module

public import LeanPolar.Mueller.OperationalPhysicality

/-!
# Regression checks for the layered finite operational Mueller predicate
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    M.CovarianceAdmissible := by
  exact hM.covarianceAdmissible

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    ∃ w K, WeightedKrausCompletelyPositive w K := by
  exact hM.completelyPositive

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (ψ : JonesVec) :
    ∃ w K,
      coherencyIntensity
          (weightedActCoherency w K ψ.toCoherency) ≤
        coherencyIntensity ψ.toCoherency := by
  exact hM.trace_nonincreasing ψ

end Examples
end LeanPolar
