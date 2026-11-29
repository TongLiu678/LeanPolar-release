module

public import LeanPolar.Instrument.LinearStokes
import Mathlib.Tactic.Linarith

/-!
# Closed componentwise uncertainty bounds

Intervals are represented by Mathlib's `Set.Icc`; this module only adds the
pointwise predicates needed by the calibration model.
-/

@[expose] public section

namespace LeanPolar

namespace Interval

/-- Closed real interval, using Mathlib's canonical `Set.Icc` representation. -/
abbrev Closed (lower upper : ℝ) : Set ℝ := Set.Icc lower upper

/-- Every component lies between its supplied lower and upper endpoints. -/
def ComponentwiseBetween {ι : Type*} (lower upper value : ι → ℝ) : Prop :=
  ∀ i, value i ∈ Set.Icc (lower i) (upper i)

/-- Every component lies in the closed interval `nominal ± radius`. -/
def ComponentwiseRadius {ι : Type*} (nominal radius value : ι → ℝ) : Prop :=
  ∀ i, value i ∈ Set.Icc (nominal i - radius i) (nominal i + radius i)

/-- Matrix-valued version of `ComponentwiseRadius`. -/
def MatrixComponentwiseRadius {ι κ : Type*}
    (nominal radius value : ι → κ → ℝ) : Prop :=
  ∀ i j, value i j ∈ Set.Icc (nominal i j - radius i j) (nominal i j + radius i j)

/-- Membership in `center ± radius` is equivalent to an absolute deviation
bound. -/
theorem mem_Icc_sub_add_iff_abs_sub_le {center radius value : ℝ} :
    value ∈ Set.Icc (center - radius) (center + radius) ↔
      |value - center| ≤ radius := by
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlower, hupper⟩
    constructor <;> linarith
  · rintro ⟨hlower, hupper⟩
    constructor <;> linarith

/-- Extract an absolute deviation bound from a componentwise interval. -/
theorem ComponentwiseRadius.abs_sub_le {ι : Type*}
    {nominal radius value : ι → ℝ}
    (h : ComponentwiseRadius nominal radius value) (i : ι) :
    |value i - nominal i| ≤ radius i :=
  mem_Icc_sub_add_iff_abs_sub_le.mp (h i)

/-- Extract an absolute coefficient deviation from a matrix interval. -/
theorem MatrixComponentwiseRadius.abs_sub_le {ι κ : Type*}
    {nominal radius value : ι → κ → ℝ}
    (h : MatrixComponentwiseRadius nominal radius value) (i : ι) (j : κ) :
    |value i j - nominal i j| ≤ radius i j :=
  mem_Icc_sub_add_iff_abs_sub_le.mp (h i j)

/-- Enlarging every radius preserves componentwise admissibility. -/
theorem ComponentwiseRadius.mono {ι : Type*}
    {nominal small large value : ι → ℝ}
    (h : ComponentwiseRadius nominal small value)
    (hRadius : ∀ i, small i ≤ large i) :
    ComponentwiseRadius nominal large value := by
  intro i
  rw [mem_Icc_sub_add_iff_abs_sub_le]
  exact (h.abs_sub_le i).trans (hRadius i)

/-- Enlarging every matrix radius preserves admissibility. -/
theorem MatrixComponentwiseRadius.mono {ι κ : Type*}
    {nominal small large value : ι → κ → ℝ}
    (h : MatrixComponentwiseRadius nominal small value)
    (hRadius : ∀ i j, small i j ≤ large i j) :
    MatrixComponentwiseRadius nominal large value := by
  intro i j
  rw [mem_Icc_sub_add_iff_abs_sub_le]
  exact (h.abs_sub_le i j).trans (hRadius i j)

end Interval

end LeanPolar
