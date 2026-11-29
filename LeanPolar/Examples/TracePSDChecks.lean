module

public import LeanPolar.Mueller.TracePSD
import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder MatrixOrder

example {J : JonesMat} (hJ : JonesMat.IsPassive J)
    (C : Coherency) (hC : C.PosSemidef) :
    MuellerEnsemble.coherencyIntensity (JonesMat.actCoherency J C) ≤
      MuellerEnsemble.coherencyIntensity C :=
  passive_coherencyIntensity_actCoherency_le hJ C hC

example {C : Coherency} (hC : C.PosSemidef) :
    0 ≤ MuellerEnsemble.coherencyIntensity C :=
  coherencyIntensity_nonneg_of_posSemidef hC

example (w : MuellerEnsemble.EnsembleWeights)
    (K : MuellerEnsemble.JonesEnsemble) (C : Coherency)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : MuellerEnsemble.IsPassiveEnsemble K)
    (hC : C.PosSemidef) :
    MuellerEnsemble.coherencyIntensity
        (MuellerEnsemble.weightedActCoherency w K C) ≤
      MuellerEnsemble.coherencyIntensity C :=
  weightedActCoherency_trace_posSemidef_le
    w K C hw_nonneg hw_total hK hC

end LeanPolar
