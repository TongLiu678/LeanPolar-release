module

public import LeanPolar.Maxwell.PhyslibBlockSuperposition

/-!
# Compile-time checks for concrete Physlib Maxwell superposition

These examples keep the regularity hypotheses explicit: the concrete
`curl`/`div` backend is linear only under the `ContDiff` contract used by the
Physlib bridge.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge
open Physlib

noncomputable section

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (a b : ℂ)
    (electric1 electric2 magnetic1 magnetic2 : ComplexSpatialField)
    (charge1 charge2 : PhyslibSpace → ℂ)
    (current1 current2 : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric1_regular : ComplexSpatialRegularity electric1)
    (electric2_regular : ComplexSpatialRegularity electric2)
    (magnetic1_regular : ComplexSpatialRegularity magnetic1)
    (magnetic2_regular : ComplexSpatialRegularity magnetic2)
    (x : PhyslibSpace) :
    physlibBlockSpatialMaxwellResidual block omega
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2)
        (a • charge1 + b • charge2)
        (a • current1 + b • current2) x =
      a • physlibBlockSpatialMaxwellResidual block omega
          electric1 magnetic1 charge1 current1 x +
        b • physlibBlockSpatialMaxwellResidual block omega
          electric2 magnetic2 charge2 current2 x := by
  exact physlibBlockSpatialMaxwellResidual_linear_combination
    block omega a b electric1 electric2 magnetic1 magnetic2
    charge1 charge2 current1 current2 hblock electric1_regular
    electric2_regular magnetic1_regular magnetic2_regular x

example
    (block : ConstitutiveBlockField)
    (omega : ℝ)
    (a b : ℂ)
    (electric1 electric2 magnetic1 magnetic2 : ComplexSpatialField)
    (hblock : ConstitutiveBlockRegularity block)
    (electric1_regular : ComplexSpatialRegularity electric1)
    (electric2_regular : ComplexSpatialRegularity electric2)
    (magnetic1_regular : ComplexSpatialRegularity magnetic1)
    (magnetic2_regular : ComplexSpatialRegularity magnetic2)
    (h1 :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega
          electric1 magnetic1 (fun _ => 0) (fun _ => 0) x =
            ((0, 0), (0, 0)))
    (h2 :
      ∀ x,
        physlibBlockSpatialMaxwellResidual block omega
          electric2 magnetic2 (fun _ => 0) (fun _ => 0) x =
            ((0, 0), (0, 0))) :
    ∀ x,
      physlibBlockSpatialMaxwellResidual block omega
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2)
        (fun _ => 0) (fun _ => 0) x =
          ((0, 0), (0, 0)) := by
  exact physlibBlockSpatialMaxwellResidual_eq_zero_of_linear_combination
    block omega a b electric1 electric2 magnetic1 magnetic2 hblock
    electric1_regular electric2_regular magnetic1_regular magnetic2_regular h1 h2

end
end Examples
end LeanPolar
