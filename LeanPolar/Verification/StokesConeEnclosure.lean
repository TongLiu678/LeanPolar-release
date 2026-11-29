module

public import LeanPolar.Cone.Basic
public import LeanPolar.Verification.ConeEnclosure
public import LeanPolar.Verification.RobustCertificate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Rational-box enclosure for the physical Stokes cone

This instantiates the generic cone-enclosure interface with exact-real Stokes
states and four rational coordinate intervals.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

abbrev RationalStokesBox := Fin 4 → RationalInterval

/-- Conservative Lorentz-cone margin of an axis-aligned rational Stokes box. -/
def stokesBoxMargin (box : RationalStokesBox) : ℚ :=
  (box 0).lower ^ 2 - (box 1).absUpper ^ 2 -
    (box 2).absUpper ^ 2 - (box 3).absUpper ^ 2

/-- Intrinsic safety condition checked for a rational Stokes box. -/
def StokesBoxOrdered (box : RationalStokesBox) : Prop :=
  ∀ coordinate, (box coordinate).Ordered

instance (box : RationalStokesBox) : Decidable (StokesBoxOrdered box) := by
  unfold StokesBoxOrdered
  infer_instance

/-- Intrinsic safety condition checked for a rational Stokes box.  Endpoint
ordering is part of safety so a successful low-level check cannot be vacuous. -/
def StokesBoxSafe (box : RationalStokesBox) : Prop :=
  StokesBoxOrdered box ∧ 0 ≤ (box 0).lower ∧ 0 ≤ stokesBoxMargin box

instance (_box : RationalStokesBox) : Decidable (StokesBoxSafe _box) := by
  unfold StokesBoxSafe stokesBoxMargin
  infer_instance

/-- Executable rational safety decision, separated from the proof-only real
cone specification. -/
def stokesBoxDecision : ConeEnclosureDecision RationalStokesBox where
  Safe := StokesBoxSafe
  safeDecidable := fun _ => inferInstance

/-- Generic enclosure instance for exact-real Stokes values in rational boxes. -/
noncomputable def stokesBoxEnclosure :
    ConeEnclosureSpec Stokes RationalStokesBox stokesBoxDecision where
  cone := stokesPhysicalCone
  Contains box state := RealStokesInBox state box
  safe_sound := by
    intro box estimate hSafe hEstimate
    rcases hSafe with ⟨_ordered, hIntensityLower, hBoxMarginRat⟩
    have hBoxMargin :
        0 ≤ ((box 0).lower : ℝ) ^ 2 -
          ((box 1).absUpper : ℝ) ^ 2 -
          ((box 2).absUpper : ℝ) ^ 2 -
          ((box 3).absUpper : ℝ) ^ 2 := by
      exact_mod_cast hBoxMarginRat
    have hS0Lower : (box 0).lower ≤ estimate.s0 := hEstimate.1.1
    have hIntensityLowerReal : (0 : ℝ) ≤ (box 0).lower := by
      exact_mod_cast hIntensityLower
    have hS0Nonnegative : 0 ≤ estimate.s0 :=
      hIntensityLowerReal.trans hS0Lower
    have hS1Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.1
    have hS2Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.1
    have hS3Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.2
    have hS0Squares : ((box 0).lower : ℝ) ^ 2 ≤ estimate.s0 ^ 2 := by
      have hProduct :
          0 ≤ (estimate.s0 - (box 0).lower) *
            (estimate.s0 + (box 0).lower) := by
        exact mul_nonneg (sub_nonneg.mpr hS0Lower) (by linarith)
      nlinarith
    have hS1Squares :
        estimate.s1 ^ 2 ≤ ((box 1).absUpper : ℝ) ^ 2 := by
      have hAbs := abs_le.mp hS1Abs
      have hProduct :
          0 ≤ ((box 1).absUpper - estimate.s1) *
            ((box 1).absUpper + estimate.s1) := by
        exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
      nlinarith
    have hS2Squares :
        estimate.s2 ^ 2 ≤ ((box 2).absUpper : ℝ) ^ 2 := by
      have hAbs := abs_le.mp hS2Abs
      have hProduct :
          0 ≤ ((box 2).absUpper - estimate.s2) *
            ((box 2).absUpper + estimate.s2) := by
        exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
      nlinarith
    have hS3Squares :
        estimate.s3 ^ 2 ≤ ((box 3).absUpper : ℝ) ^ 2 := by
      have hAbs := abs_le.mp hS3Abs
      have hProduct :
          0 ≤ ((box 3).absUpper - estimate.s3) *
            ((box 3).absUpper + estimate.s3) := by
        exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
      nlinarith
    rw [mem_stokesPhysicalCone]
    exact ⟨hS0Nonnegative, by nlinarith⟩

/-- Explicit lower-endpoint witness used to rule out empty accepted boxes. -/
noncomputable def stokesBoxWitness (box : RationalStokesBox) : Stokes :=
  ⟨(box 0).lower, (box 1).lower, (box 2).lower, (box 3).lower⟩

theorem stokesBoxWitness_mem {box : RationalStokesBox}
    (hOrdered : StokesBoxOrdered box) :
    RealStokesInBox (stokesBoxWitness box) box := by
  constructor
  · change ((box 0).lower : ℝ) ≤ ((box 0).lower : ℝ) ∧
      ((box 0).lower : ℝ) ≤ ((box 0).upper : ℝ)
    exact ⟨le_rfl, by exact_mod_cast hOrdered 0⟩
  constructor
  · change ((box 1).lower : ℝ) ≤ ((box 1).lower : ℝ) ∧
      ((box 1).lower : ℝ) ≤ ((box 1).upper : ℝ)
    exact ⟨le_rfl, by exact_mod_cast hOrdered 1⟩
  constructor
  · change ((box 2).lower : ℝ) ≤ ((box 2).lower : ℝ) ∧
      ((box 2).lower : ℝ) ≤ ((box 2).upper : ℝ)
    exact ⟨le_rfl, by exact_mod_cast hOrdered 2⟩
  · change ((box 3).lower : ℝ) ≤ ((box 3).lower : ℝ) ∧
      ((box 3).lower : ℝ) ≤ ((box 3).upper : ℝ)
    exact ⟨le_rfl, by exact_mod_cast hOrdered 3⟩

/-- Every safe Stokes box is inhabited; safety cannot pass via an empty box. -/
theorem stokesBoxSafe_nonempty {box : RationalStokesBox}
    (hSafe : StokesBoxSafe box) :
    ∃ state, RealStokesInBox state box :=
  ⟨stokesBoxWitness box, stokesBoxWitness_mem hSafe.1⟩

@[simp]
theorem stokesBoxEnclosure_safe_iff (box : RationalStokesBox) :
    stokesBoxDecision.Safe box ↔ StokesBoxSafe box := Iff.rfl

@[simp]
theorem stokesBoxEnclosure_contains_iff
    (box : RationalStokesBox) (state : Stokes) :
    stokesBoxEnclosure.Contains box state ↔ RealStokesInBox state box := Iff.rfl

end Verification

end LeanPolar
