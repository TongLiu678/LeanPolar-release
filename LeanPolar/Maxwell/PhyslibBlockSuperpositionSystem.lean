module

public import LeanPolar.Maxwell.PhyslibBlockSuperposition

/-!
# System-level superposition for arbitrary Physlib media

The pointwise concrete residual theorem is useful by itself, but downstream
code normally consumes a `PhyslibSmoothBianisotropicSystem`.  This module
packages the same closure result at that system boundary: two source-free
solutions for the same spatial constitutive block and frequency can be
combined with arbitrary complex coefficients into a new source-free system.

The result is still semantic and regularity-indexed.  It does not assert PDE
existence, boundary-value well-posedness, or uniqueness of a field.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-- Build a source-free smooth Physlib system from a complex linear
combination of two source-free residual solutions for the same arbitrary
spatial constitutive block.  The combination is assembled through the full
concrete residual constructor, so all four Maxwell equations are retained. -/
def PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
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
    PhyslibSmoothBianisotropicSystem := by
  have electric_regular :
      ComplexSpatialRegularity (a • electric1 + b • electric2) :=
    (electric1_regular.complex_smul a).add
      (electric2_regular.complex_smul b)
  have magnetic_regular :
      ComplexSpatialRegularity (a • magnetic1 + b • magnetic2) :=
    (magnetic1_regular.complex_smul a).add
      (magnetic2_regular.complex_smul b)
  have hcurl_combination :
      complexCurl (a • magnetic1 + b • magnetic2) =
        a • complexCurl magnetic1 + b • complexCurl magnetic2 := by
    calc
      complexCurl (a • magnetic1 + b • magnetic2) =
          complexCurl (a • magnetic1) + complexCurl (b • magnetic2) :=
        complexCurl_add_of_contDiff (a • magnetic1) (b • magnetic2)
          (magnetic1_regular.complex_smul a)
          (magnetic2_regular.complex_smul b)
      _ = a • complexCurl magnetic1 + b • complexCurl magnetic2 := by
        rw [complexCurl_complex_smul_of_contDiff a magnetic1 magnetic1_regular,
          complexCurl_complex_smul_of_contDiff b magnetic2 magnetic2_regular]
  have magnetic_curl_regular :
      ComplexSpatialRegularity
        (complexCurl (a • magnetic1 + b • magnetic2)) := by
    rw [hcurl_combination]
    exact (magnetic_curl_regular1.complex_smul a).add
      (magnetic_curl_regular2.complex_smul b)
  exact PhyslibSmoothBianisotropicSystem.ofBlockResidual
    omega block (a • electric1 + b • electric2)
    (a • magnetic1 + b • magnetic2) (fun _ => 0) (fun _ => 0)
    hblock electric_regular magnetic_regular magnetic_curl_regular
    (physlibBlockSpatialMaxwellResidual_eq_zero_of_linear_combination
      block omega a b electric1 electric2 magnetic1 magnetic2 hblock
      electric1_regular electric2_regular magnetic1_regular magnetic2_regular
      h1 h2)

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_omega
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
      magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).omega = omega :=
  rfl

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_electric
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
      magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).electric =
      a • electric1 + b • electric2 :=
  rfl

@[simp]
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_magnetic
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
      magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).magnetic =
      a • magnetic1 + b • magnetic2 :=
  rfl

/-- The system-level combination has zero charge and zero impressed current,
so it is source-free in the system API as well as at the residual level. -/
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_sourceFree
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
  refine ⟨?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl

/-- All four concrete residual components vanish for the combined system. -/
theorem PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination_residual_eq_zero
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
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
          block omega a b electric1 electric2 magnetic1 magnetic2 hblock
          electric1_regular electric2_regular magnetic1_regular magnetic2_regular
          magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).electric
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
          block omega a b electric1 electric2 magnetic1 magnetic2 hblock
          electric1_regular electric2_regular magnetic1_regular magnetic2_regular
          magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).magnetic
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
          block omega a b electric1 electric2 magnetic1 magnetic2 hblock
          electric1_regular electric2_regular magnetic1_regular magnetic2_regular
          magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).charge
        (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
          block omega a b electric1 electric2 magnetic1 magnetic2 hblock
          electric1_regular electric2_regular magnetic1_regular magnetic2_regular
          magnetic_curl_regular1 magnetic_curl_regular2 h1 h2).current x =
          ((0, 0), (0, 0)) := by
  intro x
  exact PhyslibSmoothBianisotropicSystem.physlibBlockSpatialMaxwellResidual_eq_zero
    (PhyslibSmoothBianisotropicSystem.ofBlockSourceFreeLinearCombination
      block omega a b electric1 electric2 magnetic1 magnetic2 hblock
      electric1_regular electric2_regular magnetic1_regular magnetic2_regular
      magnetic_curl_regular1 magnetic_curl_regular2 h1 h2) x

end
end MaxwellBridge
end LeanPolar
