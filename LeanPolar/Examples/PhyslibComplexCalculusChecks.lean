module

public import LeanPolar.Maxwell.PhyslibComplexCalculus

/-!
# Compile-time checks for the Physlib complex spatial calculus bridge
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

example (v : ComplexSpatialVector) :
    complexCurl (fun _ : PhyslibSpace => v) = 0 := by
  exact complexCurl_const v

example (v : ComplexSpatialVector) :
    complexDiv (fun _ : PhyslibSpace => v) = 0 := by
  exact complexDiv_const v

example (field : ComplexSpatialField)
    (hregular : ComplexSpatialRegularity field) :
    complexDiv (complexCurl field) = 0 := by
  exact complexCurl_divergence_free field hregular

end
end MaxwellBridge
end LeanPolar
