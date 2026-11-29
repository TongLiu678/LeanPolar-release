module

public import LeanPolar.Maxwell.PhyslibBlockSuperpositionSystem

/-! Compile-time checks for system-level arbitrary-medium superposition. -/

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
    (hblock : ConstitutiveBlockRegularity block)
    (electric1_regular : ComplexSpatialRegularity electric1)
    (electric2_regular : ComplexSpatialRegularity electric2)
    (magnetic1_regular : ComplexSpatialRegularity magnetic1)
    (magnetic2_regular : ComplexSpatialRegularity magnetic2)
    (magnetic_curl_regular1 :
      ComplexSpatialRegularity (complexCurl magnetic1))
    (magnetic_curl_regular2 :
      ComplexSpatialRegularity (complexCurl magnetic2))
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
    (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
      block omega a b electric1 electric2 magnetic1 magnetic2 hblock
      electric1_regular electric2_regular magnetic1_regular magnetic2_regular
      magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).SourceFree := by
  exact PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_sourceFree
    block omega a b electric1 electric2 magnetic1 magnetic2 hblock
    electric1_regular electric2_regular magnetic1_regular magnetic2_regular
    magnetic_curl_regular1 magnetic_curl_regular2 h1 h2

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
    (magnetic_curl_regular1 :
      ComplexSpatialRegularity (complexCurl magnetic1))
    (magnetic_curl_regular2 :
      ComplexSpatialRegularity (complexCurl magnetic2))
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
