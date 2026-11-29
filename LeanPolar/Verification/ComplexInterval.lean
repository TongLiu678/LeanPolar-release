module

public import LeanPolar.Verification.RealIntervalLDLT
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Exact rational rectangular enclosures of complex numbers

This file lifts the exact-rational real interval operations used by the
proof-producing real `LDLᵀ` checker to rectangular complex intervals.  The
operations are deliberately limited to those required by Hermitian Schur
elimination: conjugation, ring operations, division by a certified positive
real interval, and squared modulus.  There is no general complex-interval
division operation.

All soundness statements are over exact complex numbers.  They do not model
floating-point evaluation or a numerical runtime.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace RationalInterval

/-- Squaring with a nonnegative lower endpoint.  Intersecting the ordinary
interval product with `[0, +∞)` is sound, and makes the lower endpoint exactly
zero whenever the input interval crosses zero. -/
def square (interval : RationalInterval) : RationalInterval :=
  let product := interval.mul interval
  ⟨max 0 product.lower, product.upper⟩

/-- A real containment witness also certifies that the interval is ordered. -/
theorem ordered_of_contains_real {interval : RationalInterval} {x : ℝ}
    (hx : RationalIntervalContainsReal interval x) : interval.Ordered := by
  exact_mod_cast hx.1.trans hx.2

theorem square_contains {interval : RationalInterval} {x : ℝ}
    (hx : RationalIntervalContainsReal interval x) :
    RationalIntervalContainsReal interval.square (x * x) := by
  have hProduct : RationalIntervalContainsReal (interval.mul interval) (x * x) :=
    mul_contains hx hx
  constructor
  · simp only [square, Rat.cast_max, Rat.cast_zero]
    exact max_le (mul_self_nonneg x) hProduct.1
  · exact hProduct.2

theorem square_ordered {interval : RationalInterval} (hOrdered : interval.Ordered) :
    interval.square.Ordered :=
  ordered_of_contains_real (square_contains (rationalInterval_lower_mem_real hOrdered))

theorem square_lower_nonnegative (interval : RationalInterval) :
    0 ≤ interval.square.lower := by
  simp [square]

/-- The special square lower bound is exact at zero for every interval that
contains zero, including intervals with zero as an endpoint. -/
theorem square_lower_eq_zero_of_contains_zero {interval : RationalInterval}
    (hLower : interval.lower ≤ 0) (hUpper : 0 ≤ interval.upper) :
    interval.square.lower = 0 := by
  have hProductLower : (interval.mul interval).lower ≤ 0 := by
    calc
      (interval.mul interval).lower ≤ interval.lower * interval.upper := by
        simp only [mul]
        exact (min_le_left _ _).trans (min_le_right _ _)
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hLower hUpper
  simp [square, max_eq_left hProductLower]

theorem add_ordered {left right : RationalInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.add right).Ordered :=
  ordered_of_contains_real <|
    add_contains (rationalInterval_lower_mem_real hLeft)
      (rationalInterval_lower_mem_real hRight)

theorem neg_ordered {interval : RationalInterval} (hOrdered : interval.Ordered) :
    interval.neg.Ordered :=
  ordered_of_contains_real <| neg_contains (rationalInterval_lower_mem_real hOrdered)

theorem sub_ordered {left right : RationalInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.sub right).Ordered :=
  ordered_of_contains_real <|
    sub_contains (rationalInterval_lower_mem_real hLeft)
      (rationalInterval_lower_mem_real hRight)

theorem mul_ordered {left right : RationalInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.mul right).Ordered :=
  ordered_of_contains_real <|
    mul_contains (rationalInterval_lower_mem_real hLeft)
      (rationalInterval_lower_mem_real hRight)

theorem divPositive_ordered {numerator denominator : RationalInterval}
    (hNumerator : numerator.Ordered) (hDenominator : denominator.Ordered)
    (hPositive : 0 < denominator.lower) :
    (numerator.divPositive denominator).Ordered :=
  ordered_of_contains_real <|
    divPositive_contains hPositive hDenominator
      (rationalInterval_lower_mem_real hNumerator)
      (rationalInterval_lower_mem_real hDenominator)

end RationalInterval

/-- A rectangular exact-rational enclosure in the complex plane. -/
structure RationalComplexInterval where
  re : RationalInterval
  im : RationalInterval
deriving DecidableEq, Repr

namespace RationalComplexInterval

/-- Both coordinate intervals have ordered endpoints. -/
def Ordered (interval : RationalComplexInterval) : Prop :=
  interval.re.Ordered ∧ interval.im.Ordered

instance (interval : RationalComplexInterval) : Decidable interval.Ordered := by
  unfold Ordered RationalInterval.Ordered
  infer_instance

/-- Componentwise containment of an exact complex number. -/
def Contains (interval : RationalComplexInterval) (value : ℂ) : Prop :=
  RationalIntervalContainsReal interval.re value.re ∧
    RationalIntervalContainsReal interval.im value.im

/-- Complex conjugation of a rectangular interval. -/
def conj (interval : RationalComplexInterval) : RationalComplexInterval :=
  ⟨interval.re, interval.im.neg⟩

/-- Minkowski addition of rectangular intervals. -/
def add (left right : RationalComplexInterval) : RationalComplexInterval :=
  ⟨left.re.add right.re, left.im.add right.im⟩

/-- Minkowski subtraction of rectangular intervals. -/
def sub (left right : RationalComplexInterval) : RationalComplexInterval :=
  ⟨left.re.sub right.re, left.im.sub right.im⟩

/-- Rectangular enclosure of complex multiplication. -/
def mul (left right : RationalComplexInterval) : RationalComplexInterval :=
  ⟨(left.re.mul right.re).sub (left.im.mul right.im),
    (left.re.mul right.im).add (left.im.mul right.re)⟩

/-- Componentwise division by a real interval whose lower endpoint is checked
to be positive.  This operation is total; soundness takes positivity and
orderedness as explicit hypotheses. -/
def divPositive (numerator : RationalComplexInterval)
    (denominator : RationalInterval) : RationalComplexInterval :=
  ⟨numerator.re.divPositive denominator,
    numerator.im.divPositive denominator⟩

/-- Exact rational interval enclosing the squared complex modulus. -/
def normSquare (interval : RationalComplexInterval) : RationalInterval :=
  interval.re.square.add interval.im.square

theorem ordered_of_contains {interval : RationalComplexInterval} {value : ℂ}
    (hContains : interval.Contains value) : interval.Ordered := by
  exact ⟨RationalInterval.ordered_of_contains_real hContains.1,
    RationalInterval.ordered_of_contains_real hContains.2⟩

theorem conj_contains {interval : RationalComplexInterval} {value : ℂ}
    (hContains : interval.Contains value) :
    interval.conj.Contains (star value) := by
  constructor
  · simpa [Contains, conj] using hContains.1
  · simpa [Contains, conj] using RationalInterval.neg_contains hContains.2

theorem add_contains {left right : RationalComplexInterval} {x y : ℂ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (left.add right).Contains (x + y) := by
  exact ⟨RationalInterval.add_contains hx.1 hy.1,
    RationalInterval.add_contains hx.2 hy.2⟩

theorem sub_contains {left right : RationalComplexInterval} {x y : ℂ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (left.sub right).Contains (x - y) := by
  exact ⟨RationalInterval.sub_contains hx.1 hy.1,
    RationalInterval.sub_contains hx.2 hy.2⟩

theorem mul_contains {left right : RationalComplexInterval} {x y : ℂ}
    (hx : left.Contains x) (hy : right.Contains y) :
    (left.mul right).Contains (x * y) := by
  constructor
  · simpa only [mul, Complex.mul_re] using RationalInterval.sub_contains
      (RationalInterval.mul_contains hx.1 hy.1)
      (RationalInterval.mul_contains hx.2 hy.2)
  · simpa only [mul, Complex.mul_im] using RationalInterval.add_contains
      (RationalInterval.mul_contains hx.1 hy.2)
      (RationalInterval.mul_contains hx.2 hy.1)

private theorem div_ofReal_re (value : ℂ) {denominator : ℝ}
    (hNonzero : denominator ≠ 0) :
    (value / (denominator : ℂ)).re = value.re / denominator := by
  rw [Complex.div_re, Complex.normSq_ofReal]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, add_zero]
  field_simp [hNonzero]

private theorem div_ofReal_im (value : ℂ) {denominator : ℝ}
    (hNonzero : denominator ≠ 0) :
    (value / (denominator : ℂ)).im = value.im / denominator := by
  rw [Complex.div_im, Complex.normSq_ofReal]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_div, sub_zero]
  field_simp [hNonzero]

theorem divPositive_contains {numerator : RationalComplexInterval}
    {denominator : RationalInterval} {value : ℂ} {realDenominator : ℝ}
    (hPositive : 0 < denominator.lower)
    (hOrdered : denominator.Ordered)
    (hNumerator : numerator.Contains value)
    (hDenominator : RationalIntervalContainsReal denominator realDenominator) :
    (numerator.divPositive denominator).Contains
      (value / (realDenominator : ℂ)) := by
  have hLowerReal : (0 : ℝ) < (denominator.lower : ℝ) := by
    exact_mod_cast hPositive
  have hRealPositive : 0 < realDenominator := hLowerReal.trans_le hDenominator.1
  constructor
  · rw [div_ofReal_re value hRealPositive.ne']
    exact RationalInterval.divPositive_contains hPositive hOrdered
      hNumerator.1 hDenominator
  · rw [div_ofReal_im value hRealPositive.ne']
    exact RationalInterval.divPositive_contains hPositive hOrdered
      hNumerator.2 hDenominator

theorem normSquare_contains {interval : RationalComplexInterval} {value : ℂ}
    (hContains : interval.Contains value) :
    RationalIntervalContainsReal interval.normSquare (Complex.normSq value) := by
  rw [Complex.normSq_apply]
  exact RationalInterval.add_contains
    (RationalInterval.square_contains hContains.1)
    (RationalInterval.square_contains hContains.2)

theorem normSquare_lower_nonnegative (interval : RationalComplexInterval) :
    0 ≤ interval.normSquare.lower := by
  exact add_nonneg (RationalInterval.square_lower_nonnegative interval.re)
    (RationalInterval.square_lower_nonnegative interval.im)

/-- If both coordinate intervals contain zero, the norm-square enclosure starts
at exactly zero.  This rules out the common but unsound endpoint-squaring rule
that assigns a positive lower bound to a cross-zero interval. -/
theorem normSquare_lower_eq_zero_of_coordinates_contain_zero
    {interval : RationalComplexInterval}
    (hReLower : interval.re.lower ≤ 0) (hReUpper : 0 ≤ interval.re.upper)
    (hImLower : interval.im.lower ≤ 0) (hImUpper : 0 ≤ interval.im.upper) :
    interval.normSquare.lower = 0 := by
  simp only [normSquare, RationalInterval.add]
  rw [RationalInterval.square_lower_eq_zero_of_contains_zero hReLower hReUpper,
    RationalInterval.square_lower_eq_zero_of_contains_zero hImLower hImUpper]
  norm_num

theorem conj_ordered {interval : RationalComplexInterval}
    (hOrdered : interval.Ordered) : interval.conj.Ordered :=
  ⟨hOrdered.1, RationalInterval.neg_ordered hOrdered.2⟩

theorem add_ordered {left right : RationalComplexInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.add right).Ordered :=
  ⟨RationalInterval.add_ordered hLeft.1 hRight.1,
    RationalInterval.add_ordered hLeft.2 hRight.2⟩

theorem sub_ordered {left right : RationalComplexInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.sub right).Ordered :=
  ⟨RationalInterval.sub_ordered hLeft.1 hRight.1,
    RationalInterval.sub_ordered hLeft.2 hRight.2⟩

theorem mul_ordered {left right : RationalComplexInterval}
    (hLeft : left.Ordered) (hRight : right.Ordered) :
    (left.mul right).Ordered :=
  ⟨RationalInterval.sub_ordered
      (RationalInterval.mul_ordered hLeft.1 hRight.1)
      (RationalInterval.mul_ordered hLeft.2 hRight.2),
    RationalInterval.add_ordered
      (RationalInterval.mul_ordered hLeft.1 hRight.2)
      (RationalInterval.mul_ordered hLeft.2 hRight.1)⟩

theorem divPositive_ordered {numerator : RationalComplexInterval}
    {denominator : RationalInterval} (hNumerator : numerator.Ordered)
    (hDenominator : denominator.Ordered) (hPositive : 0 < denominator.lower) :
    (numerator.divPositive denominator).Ordered :=
  ⟨RationalInterval.divPositive_ordered hNumerator.1 hDenominator hPositive,
    RationalInterval.divPositive_ordered hNumerator.2 hDenominator hPositive⟩

theorem normSquare_ordered {interval : RationalComplexInterval}
    (hOrdered : interval.Ordered) : interval.normSquare.Ordered :=
  RationalInterval.add_ordered
    (RationalInterval.square_ordered hOrdered.1)
    (RationalInterval.square_ordered hOrdered.2)

end RationalComplexInterval

end Verification

end LeanPolar
