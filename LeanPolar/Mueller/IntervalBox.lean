module

public import LeanPolar.Mueller.Covariance
public import LeanPolar.Verification.ComplexIntervalLDLH
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact interval image of a Mueller-coordinate box

The input of this module is a real `4 x 4` Mueller-coordinate box.  The
complex target box is not supplied independently: it is recomputed from that
real box using LeanPolar's fixed `muellerToCoherency` formula and exact
rational interval arithmetic.

The main theorem proves that every exact-real Mueller matrix in the original
box maps into the recomputed complex rectangle box.  This is only a statement
about the repository's covariance coordinate map; it does not assert
passivity, reciprocity or realizability by a laboratory device.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Componentwise membership in a real Mueller-coordinate interval box. -/
def MuellerMatrixInBox (M : MuellerMatrix)
    (box : RationalMatrixBox (Fin 4)) : Prop :=
  RealMatrixInBox M box

namespace RationalInterval

/-- Exact interval division by four, used by every entry of the fixed
Mueller-to-covariance map. -/
def quarter (interval : RationalInterval) : RationalInterval :=
  interval.divPositive (RationalInterval.point 4)

theorem quarter_contains {interval : RationalInterval} {value : ℝ}
    (hContains : RationalIntervalContainsReal interval value) :
    RationalIntervalContainsReal interval.quarter (value / 4) := by
  apply divPositive_contains (denominator := RationalInterval.point 4)
  · norm_num [RationalInterval.point]
  · simp [RationalInterval.Ordered, RationalInterval.point]
  · exact hContains
  · norm_num [RationalInterval.point, RationalIntervalContainsReal]

theorem quarter_ordered {interval : RationalInterval}
    (hOrdered : interval.Ordered) : interval.quarter.Ordered := by
  apply divPositive_ordered hOrdered
  · simp [RationalInterval.Ordered, RationalInterval.point]
  · norm_num [RationalInterval.point]

end RationalInterval

/-- `(a + b) / 4` in exact rational interval arithmetic. -/
def intervalQuarterAdd (a b : RationalInterval) : RationalInterval :=
  (a.add b).quarter

/-- `(a - b) / 4` in exact rational interval arithmetic. -/
def intervalQuarterSub (a b : RationalInterval) : RationalInterval :=
  (a.sub b).quarter

/-- `(a + b + c + d) / 4` with a fixed expression tree. -/
def intervalQuarterAdd4 (a b c d : RationalInterval) : RationalInterval :=
  ((a.add b).add (c.add d)).quarter

/-- `(a - b + c - d) / 4` with a fixed expression tree. -/
def intervalQuarterSubAddSub (a b c d : RationalInterval) : RationalInterval :=
  ((a.sub b).add (c.sub d)).quarter

/-- `(a + b - c - d) / 4` with a fixed expression tree. -/
def intervalQuarterAddSubSub (a b c d : RationalInterval) : RationalInterval :=
  ((a.add b).sub (c.add d)).quarter

/-- `(a - b - c + d) / 4` with a fixed expression tree. -/
def intervalQuarterSubSubAdd (a b c d : RationalInterval) : RationalInterval :=
  ((a.sub b).sub (c.sub d)).quarter

/-- A rectangular complex interval from independently recomputed real and
imaginary coordinate intervals. -/
def complexRectangle (re im : RationalInterval) : RationalComplexInterval :=
  ⟨re, im⟩

/-- A rectangular complex interval constrained to the real axis. -/
def realRectangle (re : RationalInterval) : RationalComplexInterval :=
  complexRectangle re (RationalInterval.point 0)

/-- Exact rational interval image of a real Mueller-coordinate box under the
fixed sixteen-entry covariance map.  No complex target box is accepted as
input to this definition. -/
def muellerBoxToCoherencyBox
    (box : RationalMatrixBox (Fin 4)) : RationalComplexMatrixBox (Fin 4) :=
  !![
    realRectangle (intervalQuarterAdd4 (box 0 0) (box 0 1) (box 1 0) (box 1 1)),
      complexRectangle
        (intervalQuarterAdd (box 0 2) (box 1 2))
        (intervalQuarterAdd (box 0 3) (box 1 3)),
      complexRectangle
        (intervalQuarterAdd (box 2 0) (box 2 1))
        (intervalQuarterAdd (box 3 0) (box 3 1)).neg,
      complexRectangle
        (intervalQuarterAdd (box 2 2) (box 3 3))
        (intervalQuarterSub (box 2 3) (box 3 2));
    complexRectangle
        (intervalQuarterAdd (box 0 2) (box 1 2))
        (intervalQuarterAdd (box 0 3) (box 1 3)).neg,
      realRectangle
        (intervalQuarterSubAddSub (box 0 0) (box 0 1) (box 1 0) (box 1 1)),
      complexRectangle
        (intervalQuarterSub (box 2 2) (box 3 3))
        (intervalQuarterAdd (box 2 3) (box 3 2)).neg,
      complexRectangle
        (intervalQuarterSub (box 2 0) (box 2 1))
        (intervalQuarterSub (box 3 0) (box 3 1)).neg;
    complexRectangle
        (intervalQuarterAdd (box 2 0) (box 2 1))
        (intervalQuarterAdd (box 3 0) (box 3 1)),
      complexRectangle
        (intervalQuarterSub (box 2 2) (box 3 3))
        (intervalQuarterAdd (box 2 3) (box 3 2)),
      realRectangle
        (intervalQuarterAddSubSub (box 0 0) (box 0 1) (box 1 0) (box 1 1)),
      complexRectangle
        (intervalQuarterSub (box 0 2) (box 1 2))
        (intervalQuarterSub (box 0 3) (box 1 3));
    complexRectangle
        (intervalQuarterAdd (box 2 2) (box 3 3))
        (intervalQuarterSub (box 2 3) (box 3 2)).neg,
      complexRectangle
        (intervalQuarterSub (box 2 0) (box 2 1))
        (intervalQuarterSub (box 3 0) (box 3 1)),
      complexRectangle
        (intervalQuarterSub (box 0 2) (box 1 2))
        (intervalQuarterSub (box 0 3) (box 1 3)).neg,
      realRectangle
        (intervalQuarterSubSubAdd (box 0 0) (box 0 1) (box 1 0) (box 1 1))
  ]

private theorem intervalQuarterAdd_contains
    {a b : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal a x)
    (hy : RationalIntervalContainsReal b y) :
    RationalIntervalContainsReal (intervalQuarterAdd a b) ((x + y) / 4) := by
  exact RationalInterval.quarter_contains
    (RationalInterval.add_contains hx hy)

private theorem intervalQuarterSub_contains
    {a b : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal a x)
    (hy : RationalIntervalContainsReal b y) :
    RationalIntervalContainsReal (intervalQuarterSub a b) ((x - y) / 4) := by
  exact RationalInterval.quarter_contains
    (RationalInterval.sub_contains hx hy)

private theorem neg_intervalQuarterAdd_contains
    {a b : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal a x)
    (hy : RationalIntervalContainsReal b y) :
    RationalIntervalContainsReal (intervalQuarterAdd a b).neg
      (-(x + y) / 4) := by
  have h := RationalInterval.neg_contains
    (intervalQuarterAdd_contains hx hy)
  convert h using 1
  ring

private theorem neg_intervalQuarterSub_contains
    {a b : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal a x)
    (hy : RationalIntervalContainsReal b y) :
    RationalIntervalContainsReal (intervalQuarterSub a b).neg
      (-(x - y) / 4) := by
  have h := RationalInterval.neg_contains
    (intervalQuarterSub_contains hx hy)
  convert h using 1
  ring

private theorem intervalQuarterAdd4_contains
    {a b c d : RationalInterval} {w x y z : ℝ}
    (hw : RationalIntervalContainsReal a w)
    (hx : RationalIntervalContainsReal b x)
    (hy : RationalIntervalContainsReal c y)
    (hz : RationalIntervalContainsReal d z) :
    RationalIntervalContainsReal (intervalQuarterAdd4 a b c d)
      ((w + x + y + z) / 4) := by
  have h := RationalInterval.quarter_contains
    (RationalInterval.add_contains
      (RationalInterval.add_contains hw hx)
      (RationalInterval.add_contains hy hz))
  rw [show (w + x + y + z) / 4 = ((w + x) + (y + z)) / 4 by ring]
  simpa [intervalQuarterAdd4] using h

private theorem intervalQuarterSubAddSub_contains
    {a b c d : RationalInterval} {w x y z : ℝ}
    (hw : RationalIntervalContainsReal a w)
    (hx : RationalIntervalContainsReal b x)
    (hy : RationalIntervalContainsReal c y)
    (hz : RationalIntervalContainsReal d z) :
    RationalIntervalContainsReal (intervalQuarterSubAddSub a b c d)
      ((w - x + y - z) / 4) := by
  have h := RationalInterval.quarter_contains
    (RationalInterval.add_contains
      (RationalInterval.sub_contains hw hx)
      (RationalInterval.sub_contains hy hz))
  rw [show (w - x + y - z) / 4 = ((w - x) + (y - z)) / 4 by ring]
  simpa [intervalQuarterSubAddSub] using h

private theorem intervalQuarterAddSubSub_contains
    {a b c d : RationalInterval} {w x y z : ℝ}
    (hw : RationalIntervalContainsReal a w)
    (hx : RationalIntervalContainsReal b x)
    (hy : RationalIntervalContainsReal c y)
    (hz : RationalIntervalContainsReal d z) :
    RationalIntervalContainsReal (intervalQuarterAddSubSub a b c d)
      ((w + x - y - z) / 4) := by
  have h := RationalInterval.quarter_contains
    (RationalInterval.sub_contains
      (RationalInterval.add_contains hw hx)
      (RationalInterval.add_contains hy hz))
  rw [show (w + x - y - z) / 4 = ((w + x) - (y + z)) / 4 by ring]
  simpa [intervalQuarterAddSubSub] using h

private theorem intervalQuarterSubSubAdd_contains
    {a b c d : RationalInterval} {w x y z : ℝ}
    (hw : RationalIntervalContainsReal a w)
    (hx : RationalIntervalContainsReal b x)
    (hy : RationalIntervalContainsReal c y)
    (hz : RationalIntervalContainsReal d z) :
    RationalIntervalContainsReal (intervalQuarterSubSubAdd a b c d)
      ((w - x - y + z) / 4) := by
  have h := RationalInterval.quarter_contains
    (RationalInterval.sub_contains
      (RationalInterval.sub_contains hw hx)
      (RationalInterval.sub_contains hy hz))
  rw [show (w - x - y + z) / 4 = ((w - x) - (y - z)) / 4 by ring]
  simpa [intervalQuarterSubSubAdd] using h

/-- Every exact-real Mueller matrix in the original real box maps into the
complex box recomputed by `muellerBoxToCoherencyBox`. -/
theorem muellerToCoherency_mem_mappedBox
    {M : MuellerMatrix} {box : RationalMatrixBox (Fin 4)}
    (hContains : MuellerMatrixInBox M box) :
    ComplexMatrixInBox (muellerToCoherency M)
      (muellerBoxToCoherencyBox box) := by
  intro row column
  fin_cases row <;> fin_cases column
  all_goals
    constructor
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, intervalQuarterAdd4] using
      intervalQuarterAdd4_contains (hContains 0 0) (hContains 0 1)
        (hContains 1 0) (hContains 1 1)
  · norm_num [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, RationalInterval.point, RationalIntervalContainsReal]
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 0 2) (hContains 1 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 0 3) (hContains 1 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 2 0) (hContains 2 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      neg_intervalQuarterAdd_contains (hContains 3 0) (hContains 3 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 2 2) (hContains 3 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 2 3) (hContains 3 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 0 2) (hContains 1 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      neg_intervalQuarterAdd_contains (hContains 0 3) (hContains 1 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, intervalQuarterSubAddSub] using
      intervalQuarterSubAddSub_contains (hContains 0 0) (hContains 0 1)
        (hContains 1 0) (hContains 1 1)
  · norm_num [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, RationalInterval.point, RationalIntervalContainsReal]
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 2 2) (hContains 3 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      neg_intervalQuarterAdd_contains (hContains 2 3) (hContains 3 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 2 0) (hContains 2 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      neg_intervalQuarterSub_contains (hContains 3 0) (hContains 3 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 2 0) (hContains 2 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 3 0) (hContains 3 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 2 2) (hContains 3 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 2 3) (hContains 3 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, intervalQuarterAddSubSub] using
      intervalQuarterAddSubSub_contains (hContains 0 0) (hContains 0 1)
        (hContains 1 0) (hContains 1 1)
  · norm_num [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, RationalInterval.point, RationalIntervalContainsReal]
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 0 2) (hContains 1 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 0 3) (hContains 1 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterAdd] using
      intervalQuarterAdd_contains (hContains 2 2) (hContains 3 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      neg_intervalQuarterSub_contains (hContains 2 3) (hContains 3 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 2 0) (hContains 2 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 3 0) (hContains 3 1)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      intervalQuarterSub_contains (hContains 0 2) (hContains 1 2)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      intervalQuarterSub] using
      neg_intervalQuarterSub_contains (hContains 0 3) (hContains 1 3)
  · simpa [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, intervalQuarterSubSubAdd] using
      intervalQuarterSubSubAdd_contains (hContains 0 0) (hContains 0 1)
        (hContains 1 0) (hContains 1 1)
  · norm_num [muellerToCoherency, muellerBoxToCoherencyBox, complexRectangle,
      realRectangle, RationalInterval.point, RationalIntervalContainsReal]

/-- The mapped matrix is Hermitian independently of interval widths. -/
theorem muellerToCoherency_hermitian_mem_mappedBox
    {M : MuellerMatrix} {box : RationalMatrixBox (Fin 4)}
    (hContains : MuellerMatrixInBox M box) :
    HermitianComplexMatrixInBox (muellerToCoherency M)
      (muellerBoxToCoherencyBox box) :=
  ⟨muellerToCoherency_isHermitian M,
    muellerToCoherency_mem_mappedBox hContains⟩

end Verification

end LeanPolar
