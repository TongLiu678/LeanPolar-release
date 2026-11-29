module

public import LeanPolar.Verification.Binary64
public import LeanPolar.Verification.GramResidualEnclosure
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof-producing real interval `LDLᵀ` certificates

The producer may suggest pivots, multipliers, Schur boxes and a permutation,
but all of those data are recomputed with exact rational interval arithmetic by
the decidable predicate below.  The soundness theorem quantifies over every
exact-real symmetric matrix in the original target box.

The recursive index is deliberately `Unit ⊕ …`: it matches Mathlib's
`Matrix.fromBlocks` and Schur-complement theorem definitionally.  Failure of
the checker is only non-acceptance/unknown; this file proves no completeness
claim for interval elimination.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace RationalInterval

/-- Exact interval addition. -/
def add (left right : RationalInterval) : RationalInterval :=
  ⟨left.lower + right.lower, left.upper + right.upper⟩

/-- Exact interval negation. -/
def neg (interval : RationalInterval) : RationalInterval :=
  ⟨-interval.upper, -interval.lower⟩

/-- Exact interval subtraction. -/
def sub (left right : RationalInterval) : RationalInterval :=
  ⟨left.lower - right.upper, left.upper - right.lower⟩

/-- Four-corner interval multiplication over the rationals. -/
def mul (left right : RationalInterval) : RationalInterval :=
  let ac := left.lower * right.lower
  let ad := left.lower * right.upper
  let bc := left.upper * right.lower
  let bd := left.upper * right.upper
  ⟨min (min ac ad) (min bc bd), max (max ac ad) (max bc bd)⟩

/-- Reciprocal of an interval already certified to be strictly positive.
Validity checks the precondition separately; the function itself stays total. -/
def reciprocalPositive (interval : RationalInterval) : RationalInterval :=
  ⟨interval.upper⁻¹, interval.lower⁻¹⟩

/-- Division by an interval whose lower endpoint is certified positive. -/
def divPositive (numerator denominator : RationalInterval) : RationalInterval :=
  numerator.mul denominator.reciprocalPositive

theorem add_contains {left right : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal left x)
    (hy : RationalIntervalContainsReal right y) :
    RationalIntervalContainsReal (left.add right) (x + y) := by
  rcases hx with ⟨hxLower, hxUpper⟩
  rcases hy with ⟨hyLower, hyUpper⟩
  constructor <;> simp only [add] <;> push_cast <;> linarith

theorem neg_contains {interval : RationalInterval} {x : ℝ}
    (hx : RationalIntervalContainsReal interval x) :
    RationalIntervalContainsReal interval.neg (-x) := by
  rcases hx with ⟨hxLower, hxUpper⟩
  constructor <;> simp only [neg] <;> push_cast <;> linarith

theorem sub_contains {left right : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal left x)
    (hy : RationalIntervalContainsReal right y) :
    RationalIntervalContainsReal (left.sub right) (x - y) := by
  rcases hx with ⟨hxLower, hxUpper⟩
  rcases hy with ⟨hyLower, hyUpper⟩
  constructor <;> simp only [sub] <;> push_cast <;> linarith

private theorem minFour_le_mul
    {a b c d x y : ℝ} (hab : a ≤ x) (hxb : x ≤ b)
    (hcd : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  by_cases hy : 0 ≤ y
  · have hax : a * y ≤ x * y := mul_le_mul_of_nonneg_right hab hy
    by_cases ha : 0 ≤ a
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans
        ((mul_le_mul_of_nonneg_left hcd ha).trans hax)
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        ((mul_le_mul_of_nonpos_left hyd (le_of_not_ge ha)).trans hax)
  · have hy' : y ≤ 0 := le_of_not_ge hy
    have hbx : b * y ≤ x * y := mul_le_mul_of_nonpos_right hxb hy'
    by_cases hb : 0 ≤ b
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        ((mul_le_mul_of_nonneg_left hcd hb).trans hbx)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        ((mul_le_mul_of_nonpos_left hyd (le_of_not_ge hb)).trans hbx)

private theorem mul_le_maxFour
    {a b c d x y : ℝ} (hab : a ≤ x) (hxb : x ≤ b)
    (hcd : c ≤ y) (hyd : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  by_cases hy : 0 ≤ y
  · have hxb' : x * y ≤ b * y := mul_le_mul_of_nonneg_right hxb hy
    by_cases hb : 0 ≤ b
    · exact hxb'.trans <| (mul_le_mul_of_nonneg_left hyd hb).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact hxb'.trans <| (mul_le_mul_of_nonpos_left hcd (le_of_not_ge hb)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · have hy' : y ≤ 0 := le_of_not_ge hy
    have hxa : x * y ≤ a * y := mul_le_mul_of_nonpos_right hab hy'
    by_cases ha : 0 ≤ a
    · exact hxa.trans <| (mul_le_mul_of_nonneg_left hyd ha).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact hxa.trans <| (mul_le_mul_of_nonpos_left hcd (le_of_not_ge ha)).trans
        ((le_max_left _ _).trans (le_max_left _ _))

theorem mul_contains {left right : RationalInterval} {x y : ℝ}
    (hx : RationalIntervalContainsReal left x)
    (hy : RationalIntervalContainsReal right y) :
    RationalIntervalContainsReal (left.mul right) (x * y) := by
  rcases hx with ⟨hxLower, hxUpper⟩
  rcases hy with ⟨hyLower, hyUpper⟩
  constructor
  · simpa only [mul, Rat.cast_min, Rat.cast_mul] using
      minFour_le_mul hxLower hxUpper hyLower hyUpper
  · simpa only [mul, Rat.cast_max, Rat.cast_mul] using
      mul_le_maxFour hxLower hxUpper hyLower hyUpper

theorem reciprocalPositive_contains {interval : RationalInterval} {x : ℝ}
    (hPositive : 0 < interval.lower)
    (hOrdered : interval.Ordered)
    (hx : RationalIntervalContainsReal interval x) :
    RationalIntervalContainsReal interval.reciprocalPositive x⁻¹ := by
  have hLowerReal : 0 < (interval.lower : ℝ) := by exact_mod_cast hPositive
  have hUpperReal : 0 < (interval.upper : ℝ) :=
    hLowerReal.trans_le (by exact_mod_cast hOrdered)
  have hxPositive : 0 < x := hLowerReal.trans_le hx.1
  constructor
  · simp only [reciprocalPositive, Rat.cast_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hxPositive hx.2
  · simp only [reciprocalPositive, Rat.cast_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hLowerReal hx.1

theorem divPositive_contains {numerator denominator : RationalInterval}
    {x y : ℝ} (hPositive : 0 < denominator.lower)
    (hOrdered : denominator.Ordered)
    (hx : RationalIntervalContainsReal numerator x)
    (hy : RationalIntervalContainsReal denominator y) :
    RationalIntervalContainsReal (numerator.divPositive denominator) (x / y) := by
  simpa only [divPositive, div_eq_mul_inv] using
    mul_contains hx (reciprocalPositive_contains hPositive hOrdered hy)

/-- An exact zero point interval contains only zero. -/
theorem point_zero_contains_eq_zero {x : ℝ}
    (hx : RationalIntervalContainsReal (RationalInterval.point 0) x) : x = 0 := by
  rcases hx with ⟨hLower, hUpper⟩
  norm_num [RationalInterval.point] at hLower hUpper ⊢
  exact le_antisymm hUpper hLower

end RationalInterval

/-- Recursive index exposing one pivot followed by the remaining Schur block. -/
@[reducible] def SchurIndex : Nat → Type
  | 0 => PEmpty
  | n + 1 => Unit ⊕ SchurIndex n

@[reducible] def schurIndexFintype : (n : Nat) → Fintype (SchurIndex n)
  | 0 => by simpa [SchurIndex] using (inferInstance : Fintype PEmpty)
  | n + 1 => by
      letI := schurIndexFintype n
      simpa [SchurIndex] using (inferInstance : Fintype (Unit ⊕ SchurIndex n))

instance (n : Nat) : Fintype (SchurIndex n) := schurIndexFintype n

@[reducible] def schurIndexDecidableEq : (n : Nat) → DecidableEq (SchurIndex n)
  | 0 => by simpa [SchurIndex] using (inferInstance : DecidableEq PEmpty)
  | n + 1 => by
      letI := schurIndexDecidableEq n
      simpa [SchurIndex] using (inferInstance : DecidableEq (Unit ⊕ SchurIndex n))

instance (n : Nat) : DecidableEq (SchurIndex n) := schurIndexDecidableEq n

/-- Canonical zero-based rank of a recursive Schur index. -/
def schurIndexRank : {n : Nat} → SchurIndex n → Fin n
  | 0, i => nomatch i
  | _n + 1, Sum.inl _ => 0
  | _n + 1, Sum.inr i => (schurIndexRank i).succ

/-- Canonical recursive Schur index associated with a finite ordinal. -/
def finToSchurIndex : {n : Nat} → Fin n → SchurIndex n
  | 0, i => Fin.elim0 i
  | _n + 1, i => Fin.cases (Sum.inl ())
      (fun j => Sum.inr (finToSchurIndex j)) i

theorem finToSchurIndex_schurIndexRank : {n : Nat} →
    ∀ i : SchurIndex n, finToSchurIndex (schurIndexRank i) = i
  | 0, i => nomatch i
  | _n + 1, Sum.inl _ => rfl
  | _n + 1, Sum.inr i => by
      simp only [schurIndexRank, finToSchurIndex, Fin.cases_succ]
      rw [finToSchurIndex_schurIndexRank i]

theorem schurIndexRank_finToSchurIndex : {n : Nat} →
    ∀ i : Fin n, schurIndexRank (finToSchurIndex i) = i
  | 0, i => Fin.elim0 i
  | n + 1, i => Fin.cases rfl (fun j => by
      simp only [finToSchurIndex, Fin.cases_succ, schurIndexRank]
      rw [schurIndexRank_finToSchurIndex j]) i

def schurIndexEquivFin (n : Nat) : SchurIndex n ≃ Fin n where
  toFun := schurIndexRank
  invFun := finToSchurIndex
  left_inv := finToSchurIndex_schurIndexRank
  right_inv := schurIndexRank_finToSchurIndex

/-- A producer-supplied recursive elimination trace.  `Valid` below binds each
field to the exact interval operation recomputed by Lean.  `zeroStep` is
restricted to an exact-zero pivot whose complete first row and column are
exactly zero, so it represents a direct summand rather than a general
semidefinite pivoting scheme. -/
inductive RealIntervalLDLTTrace : (n : Nat) → Type
  | nil : RealIntervalLDLTTrace 0
  | step {n : Nat}
      (pivot : RationalInterval)
      (multipliers : SchurIndex n → RationalInterval)
      (schurBox : RationalMatrixBox (SchurIndex n))
      (tail : RealIntervalLDLTTrace n) : RealIntervalLDLTTrace (n + 1)
  | zeroStep {n : Nat}
      (pivot : RationalInterval)
      (tailBox : RationalMatrixBox (SchurIndex n))
      (tail : RealIntervalLDLTTrace n) : RealIntervalLDLTTrace (n + 1)

namespace RealIntervalLDLTTrace

/-- Exact recursive checker relation.  There is no trusted arithmetic supplied
by the producer: pivot, multipliers and Schur entries must equal expressions
recomputed from the current box. -/
def Valid : {n : Nat} → RealIntervalLDLTTrace n →
    RationalMatrixBox (SchurIndex n) → Prop
  | 0, .nil, box =>
      MatrixBoxOrdered box ∧ MatrixBoxSymmetryCompatible box
  | _n + 1, .step pivot multipliers schurBox tail, box =>
      MatrixBoxOrdered box ∧
      MatrixBoxSymmetryCompatible box ∧
      pivot = box (Sum.inl ()) (Sum.inl ()) ∧
      0 < pivot.lower ∧
      (∀ i, multipliers i =
        (box (Sum.inr i) (Sum.inl ())).divPositive pivot) ∧
      (∀ i j, schurBox i j =
        (box (Sum.inr i) (Sum.inr j)).sub
          ((multipliers i).mul pivot |>.mul (multipliers j))) ∧
      tail.Valid schurBox
  | _n + 1, .zeroStep pivot tailBox tail, box =>
      MatrixBoxOrdered box ∧
      MatrixBoxSymmetryCompatible box ∧
      pivot = box (Sum.inl ()) (Sum.inl ()) ∧
      pivot = RationalInterval.point 0 ∧
      (∀ i, box (Sum.inr i) (Sum.inl ()) = RationalInterval.point 0) ∧
      (∀ i, box (Sum.inl ()) (Sum.inr i) = RationalInterval.point 0) ∧
      (∀ i j, tailBox i j = box (Sum.inr i) (Sum.inr j)) ∧
      tail.Valid tailBox

def validDecidable : {n : Nat} → (trace : RealIntervalLDLTTrace n) →
    (box : RationalMatrixBox (SchurIndex n)) → Decidable (trace.Valid box)
  | 0, .nil, box => by
      simp only [Valid, MatrixBoxOrdered, RationalInterval.Ordered,
        MatrixBoxSymmetryCompatible, rationalIntervalsOverlap]
      infer_instance
  | _n + 1, .step pivot multipliers schurBox tail, box => by
      letI := validDecidable tail schurBox
      simp only [Valid, MatrixBoxOrdered, RationalInterval.Ordered,
        MatrixBoxSymmetryCompatible, rationalIntervalsOverlap]
      infer_instance
  | _n + 1, .zeroStep pivot tailBox tail, box => by
      letI := validDecidable tail tailBox
      simp only [Valid, MatrixBoxOrdered, RationalInterval.Ordered,
        MatrixBoxSymmetryCompatible, rationalIntervalsOverlap]
      infer_instance

instance {n : Nat} (trace : RealIntervalLDLTTrace n)
    (box : RationalMatrixBox (SchurIndex n)) : Decidable (trace.Valid box) :=
  validDecidable trace box

/-- Exact-real Schur state matching the interval update stored in a trace. -/
noncomputable def realSchurStep {n : Nat}
    (state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ) :
    Matrix (SchurIndex n) (SchurIndex n) ℝ :=
  fun i j =>
    state (Sum.inr i) (Sum.inr j) -
      (state (Sum.inr i) (Sum.inl ()) / state (Sum.inl ()) (Sum.inl ())) *
        state (Sum.inl ()) (Sum.inl ()) *
      (state (Sum.inr j) (Sum.inl ()) / state (Sum.inl ()) (Sum.inl ()))

private theorem realSchurStep_isHermitian {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ}
    (hState : state.IsHermitian) : (realSchurStep state).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  have hij := hState.apply (Sum.inr i) (Sum.inr j)
  simp only [realSchurStep, star_trivial]
  rw [show state (Sum.inr j) (Sum.inr i) =
      state (Sum.inr i) (Sum.inr j) by simpa using hij]
  ring

private theorem realSchurStep_in_box {n : Nat}
    {pivot : RationalInterval}
    {multipliers : SchurIndex n → RationalInterval}
    {schurBox : RationalMatrixBox (SchurIndex n)}
    {box : RationalMatrixBox (SchurIndex (n + 1))}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ}
    (hOrdered : MatrixBoxOrdered box)
    (hPivot : pivot = box (Sum.inl ()) (Sum.inl ()))
    (hPivotPositive : 0 < pivot.lower)
    (hMultipliers : ∀ i, multipliers i =
      (box (Sum.inr i) (Sum.inl ())).divPositive pivot)
    (hSchur : ∀ i j, schurBox i j =
      (box (Sum.inr i) (Sum.inr j)).sub
        ((multipliers i).mul pivot |>.mul (multipliers j)))
    (hContains : RealMatrixInBox state box) :
    RealMatrixInBox (realSchurStep state) schurBox := by
  intro i j
  have hPivotContains : RationalIntervalContainsReal pivot
      (state (Sum.inl ()) (Sum.inl ())) := by
    simpa only [hPivot] using hContains (Sum.inl ()) (Sum.inl ())
  have hPivotOrdered : pivot.Ordered := by
    simpa only [hPivot] using hOrdered (Sum.inl ()) (Sum.inl ())
  have hMultiplierI : RationalIntervalContainsReal (multipliers i)
      (state (Sum.inr i) (Sum.inl ()) /
        state (Sum.inl ()) (Sum.inl ())) := by
    rw [hMultipliers i]
    exact RationalInterval.divPositive_contains hPivotPositive hPivotOrdered
      (hContains (Sum.inr i) (Sum.inl ())) hPivotContains
  have hMultiplierJ : RationalIntervalContainsReal (multipliers j)
      (state (Sum.inr j) (Sum.inl ()) /
        state (Sum.inl ()) (Sum.inl ())) := by
    rw [hMultipliers j]
    exact RationalInterval.divPositive_contains hPivotPositive hPivotOrdered
      (hContains (Sum.inr j) (Sum.inl ())) hPivotContains
  rw [hSchur i j]
  exact RationalInterval.sub_contains
    (hContains (Sum.inr i) (Sum.inr j))
    (RationalInterval.mul_contains
      (RationalInterval.mul_contains hMultiplierI hPivotContains)
      hMultiplierJ)

private theorem realSchurStep_eq_matrixSchur {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ}
    (hState : state.IsHermitian)
    (hPivotPositive : 0 < state (Sum.inl ()) (Sum.inl ())) :
    realSchurStep state =
      (state.submatrix Sum.inr Sum.inr -
        (state.submatrix Sum.inl Sum.inr).conjTranspose *
          (Matrix.diagonal (fun _ : Unit =>
            state (Sum.inl ()) (Sum.inl ())))⁻¹ *
          state.submatrix Sum.inl Sum.inr) := by
  ext i j
  have hSymI := hState.apply (Sum.inr i) (Sum.inl ())
  have hSymJ := hState.apply (Sum.inr j) (Sum.inl ())
  simp only [realSchurStep, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.inv_subsingleton,
    Matrix.diagonal_apply, Fintype.sum_unique, star_trivial,
    Ring.inverse_eq_inv]
  have hPivotNe : state (Sum.inl ()) (Sum.inl ()) ≠ 0 := ne_of_gt hPivotPositive
  have hSymI' : state (Sum.inl ()) (Sum.inr i) =
      state (Sum.inr i) (Sum.inl ()) := by simpa using hSymI
  have hSymJ' : state (Sum.inl ()) (Sum.inr j) =
      state (Sum.inr j) (Sum.inl ()) := by simpa using hSymJ
  simp only [hSymI', hSymJ', if_pos]
  field_simp [hPivotNe]

private theorem state_eq_fromBlocks {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ}
    (hState : state.IsHermitian) :
    state = Matrix.fromBlocks
      (Matrix.diagonal (fun _ : Unit => state (Sum.inl ()) (Sum.inl ())))
      (state.submatrix Sum.inl Sum.inr)
      (state.submatrix Sum.inl Sum.inr).conjTranspose
      (state.submatrix Sum.inr Sum.inr) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp
  · rfl
  · have h := hState.apply (Sum.inr i) (Sum.inl j)
    simpa using h.symm
  · rfl

private theorem realPosSemidef_of_zero_head {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℝ}
    (hState : state.IsHermitian)
    (hHead : state (Sum.inl ()) (Sum.inl ()) = 0)
    (hColumn : ∀ i, state (Sum.inr i) (Sum.inl ()) = 0)
    (hRow : ∀ i, state (Sum.inl ()) (Sum.inr i) = 0)
    (hTail : (state.submatrix Sum.inr Sum.inr).PosSemidef) :
    state.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hState
  intro x
  have hTailForm := hTail.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  have hStateBlock :
      state = Matrix.fromBlocks
        (0 : Matrix Unit Unit ℝ)
        (0 : Matrix Unit (SchurIndex n) ℝ)
        (0 : Matrix (SchurIndex n) Unit ℝ)
        (state.submatrix Sum.inr Sum.inr) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa using hHead
    · simpa using hRow j
    · simpa using hColumn i
    · rfl
  rw [hStateBlock, Matrix.fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, zero_add]
  rw [← Sum.elim_comp_inl_inr (star x), sumElim_dotProduct_sumElim]
  simpa [Function.comp_def] using hTailForm

/-- Soundness of a checked recursive trace for every symmetric exact-real
matrix represented by its current box. -/
theorem Valid.posSemidef {n : Nat} {trace : RealIntervalLDLTTrace n}
    {box : RationalMatrixBox (SchurIndex n)}
    (hValid : trace.Valid box)
    {state : Matrix (SchurIndex n) (SchurIndex n) ℝ}
    (hState : state.IsHermitian)
    (hContains : RealMatrixInBox state box) : state.PosSemidef := by
  induction trace with
  | nil =>
      have hZero : state = 0 := by
        ext i j
        exact PEmpty.elim i
      rw [hZero]
      exact Matrix.PosSemidef.zero
  | @zeroStep n pivot tailBox tail ih =>
      rcases hValid with
        ⟨_hOrdered, _hCompatible, hPivot, hPivotPoint,
          hColumnBox, hRowBox, hTailBox, hTailValid⟩
      have hHeadZero : state (Sum.inl ()) (Sum.inl ()) = 0 := by
        apply RationalInterval.point_zero_contains_eq_zero
        have hContainsHead := hContains (Sum.inl ()) (Sum.inl ())
        rw [← hPivot, hPivotPoint] at hContainsHead
        exact hContainsHead
      have hColumnZero : ∀ i, state (Sum.inr i) (Sum.inl ()) = 0 := by
        intro i
        apply RationalInterval.point_zero_contains_eq_zero
        have hContainsColumn := hContains (Sum.inr i) (Sum.inl ())
        rw [hColumnBox i] at hContainsColumn
        exact hContainsColumn
      have hRowZero : ∀ i, state (Sum.inl ()) (Sum.inr i) = 0 := by
        intro i
        apply RationalInterval.point_zero_contains_eq_zero
        have hContainsRow := hContains (Sum.inl ()) (Sum.inr i)
        rw [hRowBox i] at hContainsRow
        exact hContainsRow
      have hTailHermitian :
          (state.submatrix Sum.inr Sum.inr).IsHermitian := by
        rw [Matrix.IsHermitian.ext_iff]
        intro i j
        simpa using hState.apply (Sum.inr i) (Sum.inr j)
      have hTailContains :
          RealMatrixInBox (state.submatrix Sum.inr Sum.inr) tailBox := by
        intro i j
        rw [hTailBox i j]
        exact hContains (Sum.inr i) (Sum.inr j)
      have hTailPSD : (state.submatrix Sum.inr Sum.inr).PosSemidef :=
        ih hTailValid hTailHermitian hTailContains
      exact realPosSemidef_of_zero_head hState hHeadZero hColumnZero hRowZero hTailPSD
  | @step n pivot multipliers schurBox tail ih =>
      rcases hValid with
        ⟨hOrdered, _hCompatible, hPivot, hPivotPositive, hMultipliers,
          hSchur, hTail⟩
      have hPivotContains : RationalIntervalContainsReal pivot
          (state (Sum.inl ()) (Sum.inl ())) := by
        simpa only [hPivot] using hContains (Sum.inl ()) (Sum.inl ())
      have hPivotLowerReal : (0 : ℝ) < (pivot.lower : ℝ) := by
        exact_mod_cast hPivotPositive
      have hPivotReal : 0 < state (Sum.inl ()) (Sum.inl ()) :=
        hPivotLowerReal.trans_le hPivotContains.1
      have hSchurContains : RealMatrixInBox (realSchurStep state) schurBox :=
        realSchurStep_in_box hOrdered hPivot hPivotPositive hMultipliers hSchur hContains
      have hSchurPSD : (realSchurStep state).PosSemidef :=
        ih hTail (realSchurStep_isHermitian hState) hSchurContains
      let A : Matrix Unit Unit ℝ :=
        Matrix.diagonal (fun _ => state (Sum.inl ()) (Sum.inl ()))
      let B : Matrix Unit (SchurIndex n) ℝ := state.submatrix Sum.inl Sum.inr
      let D : Matrix (SchurIndex n) (SchurIndex n) ℝ :=
        state.submatrix Sum.inr Sum.inr
      have hA : A.PosDef := by
        apply Matrix.PosDef.diagonal
        intro _
        exact hPivotReal
      letI : Invertible A := hA.isUnit.invertible
      have hMatrixSchurPSD :
          (D - B.conjTranspose * A⁻¹ * B).PosSemidef := by
        simpa only [A, B, D] using (show
          (state.submatrix Sum.inr Sum.inr -
            (state.submatrix Sum.inl Sum.inr).conjTranspose *
              (Matrix.diagonal (fun _ : Unit =>
                state (Sum.inl ()) (Sum.inl ())))⁻¹ *
              state.submatrix Sum.inl Sum.inr).PosSemidef by
            rw [← realSchurStep_eq_matrixSchur hState hPivotReal]
            exact hSchurPSD)
      have hBlocksPSD :
          (Matrix.fromBlocks A B B.conjTranspose D).PosSemidef :=
        (Matrix.PosDef.fromBlocks₁₁ B D hA).2 hMatrixSchurPSD
      rw [state_eq_fromBlocks hState]
      simpa only [A, B, D] using hBlocksPSD

end RealIntervalLDLTTrace

end Verification

end LeanPolar
