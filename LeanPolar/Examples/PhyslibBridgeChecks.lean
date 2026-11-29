module

public import LeanPolar.Maxwell.PhyslibBridge

/-! The bridge is checked by the imported Physlib theorem names; the examples
below ensure the public LeanPolar API elaborates with a witness argument. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open Time

example (witness : MaxwellBridge.PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⬝ witness.potential.magneticField witness.freeSpace.c t) x = 0 := by
  exact MaxwellBridge.PhyslibMaxwellWitness.gauss_magnetic witness t x

example (witness : MaxwellBridge.PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⨯ witness.potential.electricField witness.freeSpace.c t) x =
      -∂ₜ (fun τ => witness.potential.magneticField witness.freeSpace.c τ x) t := by
  exact MaxwellBridge.PhyslibMaxwellWitness.faraday witness t x

end Examples
end LeanPolar
