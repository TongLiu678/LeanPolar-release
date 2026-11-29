module

public import LeanPolar.Maxwell.PhyslibBlockSourceFree
import Mathlib.Tactic.Ring

/-!
# Superposition in the Physlib arbitrary-medium bridge

This module connects the abstract block-linear superposition law to the
concrete Physlib curl/divergence backend.  For a fixed spatial constitutive
block and frequency, the four-component residual is complex linear in fields
and sources once the explicit regularity needed by the differential backend
is supplied.  Consequently source-free residual solutions are closed under
complex superposition.

The result is an algebraic closure theorem for the declared frequency-domain
residual.  It is not a PDE existence, uniqueness, boundary-value, dispersion,
or numerical-refinement theorem.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-- The concrete Physlib block residual is complex linear in fields and
sources, provided the regularity needed to distribute curl and divergence is
explicitly available. -/
theorem physlibBlockSpatialMaxwellResidual_linear_combination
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
  have electric_regular :
      ComplexSpatialRegularity (a • electric1 + b • electric2) :=
    (electric1_regular.complex_smul a).add
      (electric2_regular.complex_smul b)
  have magnetic_regular :
      ComplexSpatialRegularity (a • magnetic1 + b • magnetic2) :=
    (magnetic1_regular.complex_smul a).add
      (magnetic2_regular.complex_smul b)
  have displacement1_regular :
      ComplexSpatialRegularity
        (blockDisplacementFieldAtPoint block electric1 magnetic1) := by
    rw [blockDisplacementFieldAtPoint_eq_blockDisplacementField]
    exact blockDisplacementField_regular block electric1 magnetic1 hblock
      electric1_regular magnetic1_regular
  have displacement2_regular :
      ComplexSpatialRegularity
        (blockDisplacementFieldAtPoint block electric2 magnetic2) := by
    rw [blockDisplacementFieldAtPoint_eq_blockDisplacementField]
    exact blockDisplacementField_regular block electric2 magnetic2 hblock
      electric2_regular magnetic2_regular
  have induction1_regular :
      ComplexSpatialRegularity
        (blockInductionFieldAtPoint block electric1 magnetic1) := by
    rw [blockInductionFieldAtPoint_eq_blockInductionField]
    exact blockInductionField_regular block electric1 magnetic1 hblock
      electric1_regular magnetic1_regular
  have induction2_regular :
      ComplexSpatialRegularity
        (blockInductionFieldAtPoint block electric2 magnetic2) := by
    rw [blockInductionFieldAtPoint_eq_blockInductionField]
    exact blockInductionField_regular block electric2 magnetic2 hblock
      electric2_regular magnetic2_regular
  have hdisplacement :
      blockDisplacementFieldAtPoint block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) =
        a • blockDisplacementFieldAtPoint block electric1 magnetic1 +
          b • blockDisplacementFieldAtPoint block electric2 magnetic2 := by
    funext y
    exact blockDisplacementAt_linear_combination block a b
      electric1 electric2 magnetic1 magnetic2 y
  have hinduction :
      blockInductionFieldAtPoint block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) =
        a • blockInductionFieldAtPoint block electric1 magnetic1 +
          b • blockInductionFieldAtPoint block electric2 magnetic2 := by
    funext y
    exact blockInductionAt_linear_combination block a b
      electric1 electric2 magnetic1 magnetic2 y
  have hdisplacementAt :
      blockDisplacementAt block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) x =
        a • blockDisplacementAt block electric1 magnetic1 x +
          b • blockDisplacementAt block electric2 magnetic2 x := by
    exact blockDisplacementAt_linear_combination block a b
      electric1 electric2 magnetic1 magnetic2 x
  have hinductionAt :
      blockInductionAt block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) x =
        a • blockInductionAt block electric1 magnetic1 x +
          b • blockInductionAt block electric2 magnetic2 x := by
    exact blockInductionAt_linear_combination block a b
      electric1 electric2 magnetic1 magnetic2 x
  have hcurlElectric :
      complexCurl (a • electric1 + b • electric2) =
        a • complexCurl electric1 + b • complexCurl electric2 := by
    calc
      complexCurl (a • electric1 + b • electric2) =
          complexCurl (a • electric1) + complexCurl (b • electric2) :=
        complexCurl_add_of_contDiff (a • electric1) (b • electric2)
          (electric1_regular.complex_smul a)
          (electric2_regular.complex_smul b)
      _ = a • complexCurl electric1 + b • complexCurl electric2 := by
        rw [complexCurl_complex_smul_of_contDiff a electric1 electric1_regular,
          complexCurl_complex_smul_of_contDiff b electric2 electric2_regular]
  have hcurlMagnetic :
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
  have hdivDisplacement :
      complexDiv
          (blockDisplacementFieldAtPoint block
            (a • electric1 + b • electric2)
            (a • magnetic1 + b • magnetic2)) x =
        a * complexDiv
            (blockDisplacementFieldAtPoint block electric1 magnetic1) x +
          b * complexDiv
            (blockDisplacementFieldAtPoint block electric2 magnetic2) x := by
    rw [hdisplacement]
    rw [complexDiv_add_of_contDiff
      (a • blockDisplacementFieldAtPoint block electric1 magnetic1)
      (b • blockDisplacementFieldAtPoint block electric2 magnetic2)
      (displacement1_regular.complex_smul a)
      (displacement2_regular.complex_smul b)]
    rw [complexDiv_complex_smul_of_contDiff a
      (blockDisplacementFieldAtPoint block electric1 magnetic1)
      displacement1_regular]
    rw [complexDiv_complex_smul_of_contDiff b
      (blockDisplacementFieldAtPoint block electric2 magnetic2)
      displacement2_regular]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hdivInduction :
      complexDiv
          (blockInductionFieldAtPoint block
            (a • electric1 + b • electric2)
            (a • magnetic1 + b • magnetic2)) x =
        a * complexDiv
            (blockInductionFieldAtPoint block electric1 magnetic1) x +
          b * complexDiv
            (blockInductionFieldAtPoint block electric2 magnetic2) x := by
    rw [hinduction]
    rw [complexDiv_add_of_contDiff
      (a • blockInductionFieldAtPoint block electric1 magnetic1)
      (b • blockInductionFieldAtPoint block electric2 magnetic2)
      (induction1_regular.complex_smul a)
      (induction2_regular.complex_smul b)]
    rw [complexDiv_complex_smul_of_contDiff a
      (blockInductionFieldAtPoint block electric1 magnetic1)
      induction1_regular]
    rw [complexDiv_complex_smul_of_contDiff b
      (blockInductionFieldAtPoint block electric2 magnetic2)
      induction2_regular]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold physlibBlockSpatialMaxwellResidual
  rw [hcurlElectric, hcurlMagnetic, hdivDisplacement, hdivInduction,
    hdisplacementAt, hinductionAt]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · funext i
      simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
  · apply Prod.ext
    · simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring

/-- Source-free residual solutions of the same arbitrary constitutive block
and frequency are closed under arbitrary complex linear combinations. -/
theorem physlibBlockSpatialMaxwellResidual_eq_zero_of_linear_combination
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
  intro x
  have hlin :=
    physlibBlockSpatialMaxwellResidual_linear_combination
      block omega a b electric1 electric2 magnetic1 magnetic2
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hblock electric1_regular electric2_regular magnetic1_regular
      magnetic2_regular x
  have hcharges :
      (a • (fun _ : PhyslibSpace => (0 : ℂ)) +
        b • (fun _ : PhyslibSpace => (0 : ℂ))) =
        (fun _ : PhyslibSpace => (0 : ℂ)) := by
    funext y
    simp
  have hcurrent :
      (a • (fun _ : PhyslibSpace => (0 : ComplexSpatialVector)) +
        b • (fun _ : PhyslibSpace => (0 : ComplexSpatialVector))) =
        (fun _ : PhyslibSpace => (0 : ComplexSpatialVector)) := by
    funext y
    simp
  rw [hcharges, hcurrent] at hlin
  rw [h1 x, h2 x] at hlin
  convert hlin using 1 <;> ext <;> simp

end
end MaxwellBridge
end LeanPolar
