module

public import LeanPolar.Mueller.TraceGain

/-!
# Regression checks for the coherency trace/gain bridge

These checks keep the algebraic trace statement separate from a Poynting-flux
or instrument-calibration claim.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example (J : JonesMat) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) =
      JonesVec.intensity (Matrix.mulVec J ψ) := by
  exact coherencyIntensity_actCoherency_pure J ψ

example {J : JonesMat} (hJ : JonesMat.IsPassive J) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  exact passive_coherencyIntensity_actCoherency_pure_le hJ ψ

example (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : IsPassiveEnsemble K) :
    coherencyIntensity
        (weightedActCoherency w K ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  exact weightedActCoherency_trace_pure_le w K ψ hw_nonneg hw_total hK

end Examples
end LeanPolar
