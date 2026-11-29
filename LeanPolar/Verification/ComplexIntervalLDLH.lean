module

public import LeanPolar.Verification.ComplexInterval
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof-producing complex interval `LDLᴴ` traces

An untrusted producer may supply a permutation and a recursive interval Schur
trace.  `ComplexIntervalLDLHTrace.Valid` recomputes every multiplier and Schur
rectangle with exact rational interval arithmetic.  Accepted traces prove PSD
for every exact Hermitian complex matrix in the input box.

The checker supports either a strictly positive scalar pivot or an exact-zero
direct-summand pivot whose complete row and column are certified zero.  This
remains a sufficient checker, not a complete PSD decision procedure: it does
not implement dynamic pivoting, correlation-loss recovery, or `2 x 2` pivot
blocks.  Rejection means only non-acceptance/unknown.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace RationalComplexInterval

/-- The degenerate rectangular complex interval containing exactly zero. -/
def zeroPoint : RationalComplexInterval :=
  ⟨RationalInterval.point 0, RationalInterval.point 0⟩

/-- The exact complex zero rectangle contains only zero. -/
theorem zeroPoint_contains_eq_zero {z : ℂ} (hz : zeroPoint.Contains z) : z = 0 := by
  apply Complex.ext
  · simpa using RationalInterval.point_zero_contains_eq_zero hz.1
  · simpa using RationalInterval.point_zero_contains_eq_zero hz.2

end RationalComplexInterval

/-- Axis-aligned rational rectangular enclosure of a square complex matrix. -/
abbrev RationalComplexMatrixBox (n : Type) :=
  Matrix n n RationalComplexInterval

/-- Entrywise exact-complex containment. -/
def ComplexMatrixInBox {n : Type} (state : Matrix n n ℂ)
    (box : RationalComplexMatrixBox n) : Prop :=
  ∀ i j, (box i j).Contains (state i j)

/-- Hermitian matrix containment; rectangular entry boxes alone cannot encode
the conjugate coupling between mirrored entries. -/
def HermitianComplexMatrixInBox {n : Type} (state : Matrix n n ℂ)
    (box : RationalComplexMatrixBox n) : Prop :=
  state.IsHermitian ∧ ComplexMatrixInBox state box

/-- Every real and imaginary coordinate interval is ordered. -/
def ComplexMatrixBoxOrdered {n : Type}
    (box : RationalComplexMatrixBox n) : Prop :=
  ∀ i j, (box i j).Ordered

instance {n : Type} [Fintype n]
    (box : RationalComplexMatrixBox n) :
    Decidable (ComplexMatrixBoxOrdered box) := by
  unfold ComplexMatrixBoxOrdered RationalComplexInterval.Ordered
    RationalInterval.Ordered
  infer_instance

/-- Diagonal rectangles are constrained to the real axis exactly. -/
def ComplexMatrixBoxDiagonalReal {n : Type}
    (box : RationalComplexMatrixBox n) : Prop :=
  ∀ i, (box i i).im.lower = 0 ∧ (box i i).im.upper = 0

instance {n : Type} [Fintype n]
    (box : RationalComplexMatrixBox n) :
    Decidable (ComplexMatrixBoxDiagonalReal box) := by
  unfold ComplexMatrixBoxDiagonalReal
  infer_instance

/-- Two complex rectangles have a common exact complex point. -/
def rationalComplexIntervalsOverlap (left right : RationalComplexInterval) : Prop :=
  rationalIntervalsOverlap left.re right.re ∧
    rationalIntervalsOverlap left.im right.im

instance (left right : RationalComplexInterval) :
    Decidable (rationalComplexIntervalsOverlap left right) := by
  unfold rationalComplexIntervalsOverlap rationalIntervalsOverlap
  infer_instance

/-- Every mirrored pair can contain conjugate values. -/
def ComplexMatrixBoxConjugateCompatible {n : Type}
    (box : RationalComplexMatrixBox n) : Prop :=
  ∀ i j, rationalComplexIntervalsOverlap (box i j) (box j i).conj

instance {n : Type} [Fintype n]
    (box : RationalComplexMatrixBox n) :
    Decidable (ComplexMatrixBoxConjugateCompatible box) := by
  unfold ComplexMatrixBoxConjugateCompatible rationalComplexIntervalsOverlap
    rationalIntervalsOverlap RationalComplexInterval.conj RationalInterval.neg
  infer_instance

/-- Embed a real interval as a complex rectangle with identically zero
imaginary part. -/
def RationalInterval.asComplex (interval : RationalInterval) :
    RationalComplexInterval :=
  ⟨interval, RationalInterval.point 0⟩

theorem RationalInterval.asComplex_contains {interval : RationalInterval}
    {value : ℝ} (hContains : RationalIntervalContainsReal interval value) :
    interval.asComplex.Contains (value : ℂ) := by
  exact ⟨hContains, by simp [RationalInterval.asComplex,
    RationalInterval.point, RationalIntervalContainsReal]⟩

/-- Schur correction enclosure.  On diagonal entries the identity
`z * p * star z = p * normSq z` is used to preserve the exactly real diagonal;
off-diagonal entries use ordinary rectangular complex multiplication. -/
def complexSchurCorrection {n : Nat} (pivot : RationalInterval)
    (multipliers : SchurIndex n → RationalComplexInterval)
    (i j : SchurIndex n) : RationalComplexInterval :=
  if i = j then
    (pivot.mul (multipliers i).normSquare).asComplex
  else
    ((multipliers i).mul pivot.asComplex).mul (multipliers j).conj

/-- Producer-supplied recursive complex Hermitian elimination trace. -/
inductive ComplexIntervalLDLHTrace : (n : Nat) → Type
  | nil : ComplexIntervalLDLHTrace 0
  | step {n : Nat}
      (pivot : RationalInterval)
      (multipliers : SchurIndex n → RationalComplexInterval)
      (schurBox : RationalComplexMatrixBox (SchurIndex n))
      (tail : ComplexIntervalLDLHTrace n) : ComplexIntervalLDLHTrace (n + 1)
  | zeroStep {n : Nat}
      (pivot : RationalInterval)
      (tailBox : RationalComplexMatrixBox (SchurIndex n))
      (tail : ComplexIntervalLDLHTrace n) : ComplexIntervalLDLHTrace (n + 1)

namespace ComplexIntervalLDLHTrace

/-- Exact recursive checker relation.  At every level it checks rectangular
ordering, real diagonals, and conjugate compatibility.  A `step` checks a
strictly positive real pivot and exact multiplier/Schur recomputation; a
`zeroStep` accepts only an exact-zero direct summand and recurses on the exact
trailing principal box. -/
def Valid : {n : Nat} → ComplexIntervalLDLHTrace n →
    RationalComplexMatrixBox (SchurIndex n) → Prop
  | 0, .nil, box =>
      ComplexMatrixBoxOrdered box ∧
      ComplexMatrixBoxDiagonalReal box ∧
      ComplexMatrixBoxConjugateCompatible box
  | _n + 1, .step pivot multipliers schurBox tail, box =>
      ComplexMatrixBoxOrdered box ∧
      ComplexMatrixBoxDiagonalReal box ∧
      ComplexMatrixBoxConjugateCompatible box ∧
      pivot = (box (Sum.inl ()) (Sum.inl ())).re ∧
      0 < pivot.lower ∧
      (∀ i, multipliers i =
        (box (Sum.inr i) (Sum.inl ())).divPositive pivot) ∧
      (∀ i j, schurBox i j =
        (box (Sum.inr i) (Sum.inr j)).sub
          (complexSchurCorrection pivot multipliers i j)) ∧
      tail.Valid schurBox
  | _n + 1, .zeroStep pivot tailBox tail, box =>
      ComplexMatrixBoxOrdered box ∧
      ComplexMatrixBoxDiagonalReal box ∧
      ComplexMatrixBoxConjugateCompatible box ∧
      pivot = (box (Sum.inl ()) (Sum.inl ())).re ∧
      pivot = RationalInterval.point 0 ∧
      (box (Sum.inl ()) (Sum.inl ())).im = RationalInterval.point 0 ∧
      (∀ i, box (Sum.inr i) (Sum.inl ()) = RationalComplexInterval.zeroPoint) ∧
      (∀ i, box (Sum.inl ()) (Sum.inr i) = RationalComplexInterval.zeroPoint) ∧
      (∀ i j, tailBox i j = box (Sum.inr i) (Sum.inr j)) ∧
      tail.Valid tailBox

def validDecidable : {n : Nat} → (trace : ComplexIntervalLDLHTrace n) →
    (box : RationalComplexMatrixBox (SchurIndex n)) → Decidable (trace.Valid box)
  | 0, .nil, box => by
      simp only [Valid, ComplexMatrixBoxOrdered,
        RationalComplexInterval.Ordered, RationalInterval.Ordered,
        ComplexMatrixBoxDiagonalReal, ComplexMatrixBoxConjugateCompatible,
        rationalComplexIntervalsOverlap, rationalIntervalsOverlap,
        RationalComplexInterval.conj, RationalInterval.neg]
      infer_instance
  | _n + 1, .step pivot multipliers schurBox tail, box => by
      letI := validDecidable tail schurBox
      simp only [Valid, ComplexMatrixBoxOrdered,
        RationalComplexInterval.Ordered, RationalInterval.Ordered,
        ComplexMatrixBoxDiagonalReal, ComplexMatrixBoxConjugateCompatible,
        rationalComplexIntervalsOverlap, rationalIntervalsOverlap,
        RationalComplexInterval.conj, RationalInterval.neg]
      infer_instance
  | _n + 1, .zeroStep pivot tailBox tail, box => by
      letI := validDecidable tail tailBox
      simp only [Valid, ComplexMatrixBoxOrdered,
        RationalComplexInterval.Ordered, RationalInterval.Ordered,
        ComplexMatrixBoxDiagonalReal, ComplexMatrixBoxConjugateCompatible,
        rationalComplexIntervalsOverlap, rationalIntervalsOverlap,
        RationalComplexInterval.conj, RationalInterval.neg]
      infer_instance

instance {n : Nat} (trace : ComplexIntervalLDLHTrace n)
    (box : RationalComplexMatrixBox (SchurIndex n)) :
    Decidable (trace.Valid box) := validDecidable trace box

/-- Exact complex Schur state matching the interval update stored in a trace.
The pivot is represented by the real part of the Hermitian diagonal entry. -/
noncomputable def complexSchurStep {n : Nat}
    (state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ) :
    Matrix (SchurIndex n) (SchurIndex n) ℂ :=
  fun i j =>
    let pivot : ℂ := (state (Sum.inl ()) (Sum.inl ())).re
    state (Sum.inr i) (Sum.inr j) -
      (state (Sum.inr i) (Sum.inl ()) / pivot) * pivot *
        star (state (Sum.inr j) (Sum.inl ()) / pivot)

private theorem hermitian_diagonal_im_eq_zero {n : Type}
    {state : Matrix n n ℂ} (hState : state.IsHermitian) (i : n) :
    (state i i).im = 0 := by
  exact Complex.conj_eq_iff_im.mp (hState.apply i i)

private theorem hermitian_diagonal_eq_ofReal {n : Type}
    {state : Matrix n n ℂ} (hState : state.IsHermitian) (i : n) :
    state i i = ((state i i).re : ℂ) := by
  exact (Complex.conj_eq_iff_re.mp (hState.apply i i)).symm

private theorem star_ofReal_eq (value : ℝ) :
    star (value : ℂ) = (value : ℂ) := by
  rw [← starRingEnd_apply]
  exact Complex.conj_ofReal value

private theorem complexSchurStep_isHermitian {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ}
    (hState : state.IsHermitian) : (complexSchurStep state).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  have hij := hState.apply (Sum.inr i) (Sum.inr j)
  simp only [complexSchurStep]
  rw [star_sub, hij]
  simp only [star_mul, star_div₀, star_star, star_ofReal_eq]
  ring

private theorem complexSchurStep_in_box {n : Nat}
    {pivot : RationalInterval}
    {multipliers : SchurIndex n → RationalComplexInterval}
    {schurBox : RationalComplexMatrixBox (SchurIndex n)}
    {box : RationalComplexMatrixBox (SchurIndex (n + 1))}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ}
    (hOrdered : ComplexMatrixBoxOrdered box)
    (hPivot : pivot = (box (Sum.inl ()) (Sum.inl ())).re)
    (hPivotPositive : 0 < pivot.lower)
    (hMultipliers : ∀ i, multipliers i =
      (box (Sum.inr i) (Sum.inl ())).divPositive pivot)
    (hSchur : ∀ i j, schurBox i j =
      (box (Sum.inr i) (Sum.inr j)).sub
        (complexSchurCorrection pivot multipliers i j))
    (hContains : ComplexMatrixInBox state box) :
    ComplexMatrixInBox (complexSchurStep state) schurBox := by
  intro i j
  have hPivotContains : RationalIntervalContainsReal pivot
      (state (Sum.inl ()) (Sum.inl ())).re := by
    simpa only [hPivot] using (hContains (Sum.inl ()) (Sum.inl ())).1
  have hPivotOrdered : pivot.Ordered := by
    simpa only [hPivot] using (hOrdered (Sum.inl ()) (Sum.inl ())).1
  have hMultiplierI : (multipliers i).Contains
      (state (Sum.inr i) (Sum.inl ()) /
        ((state (Sum.inl ()) (Sum.inl ())).re : ℂ)) := by
    rw [hMultipliers i]
    exact RationalComplexInterval.divPositive_contains hPivotPositive hPivotOrdered
      (hContains (Sum.inr i) (Sum.inl ())) hPivotContains
  have hMultiplierJ : (multipliers j).Contains
      (state (Sum.inr j) (Sum.inl ()) /
        ((state (Sum.inl ()) (Sum.inl ())).re : ℂ)) := by
    rw [hMultipliers j]
    exact RationalComplexInterval.divPositive_contains hPivotPositive hPivotOrdered
      (hContains (Sum.inr j) (Sum.inl ())) hPivotContains
  rw [hSchur i j]
  apply RationalComplexInterval.sub_contains
    (hContains (Sum.inr i) (Sum.inr j))
  by_cases hij : i = j
  · subst j
    have hCorrectionReal : RationalIntervalContainsReal
        (pivot.mul (multipliers i).normSquare)
        ((state (Sum.inl ()) (Sum.inl ())).re *
          Complex.normSq
            (state (Sum.inr i) (Sum.inl ()) /
              ((state (Sum.inl ()) (Sum.inl ())).re : ℂ))) :=
      RationalInterval.mul_contains hPivotContains
        (RationalComplexInterval.normSquare_contains hMultiplierI)
    have hCorrectionComplex :=
      RationalInterval.asComplex_contains hCorrectionReal
    let z : ℂ := state (Sum.inr i) (Sum.inl ()) /
      ((state (Sum.inl ()) (Sum.inl ())).re : ℂ)
    have hMulConj : z * star z = (Complex.normSq z : ℂ) := by
      rw [← starRingEnd_apply]
      exact Complex.mul_conj z
    have hCorrectionIdentity :
        (((state (Sum.inl ()) (Sum.inl ())).re * Complex.normSq z : ℝ) : ℂ) =
          z * ((state (Sum.inl ()) (Sum.inl ())).re : ℂ) * star z := by
      rw [Complex.ofReal_mul]
      rw [← hMulConj]
      ring
    rw [hCorrectionIdentity] at hCorrectionComplex
    simpa only [complexSchurCorrection, if_pos, z] using hCorrectionComplex
  · simp only [complexSchurCorrection, if_neg hij]
    exact RationalComplexInterval.mul_contains
      (RationalComplexInterval.mul_contains hMultiplierI
        (RationalInterval.asComplex_contains hPivotContains))
      (RationalComplexInterval.conj_contains hMultiplierJ)

private theorem complexSchurStep_eq_matrixSchur {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ}
    (hState : state.IsHermitian)
    (hPivotPositive : 0 < (state (Sum.inl ()) (Sum.inl ())).re) :
    complexSchurStep state =
      (state.submatrix Sum.inr Sum.inr -
        (state.submatrix Sum.inl Sum.inr).conjTranspose *
          (Matrix.diagonal (fun _ : Unit =>
            state (Sum.inl ()) (Sum.inl ())))⁻¹ *
          state.submatrix Sum.inl Sum.inr) := by
  ext i j
  have hUpperI := hState.apply (Sum.inl ()) (Sum.inr i)
  have hUpperJ := hState.apply (Sum.inl ()) (Sum.inr j)
  have hPivotEq := hermitian_diagonal_eq_ofReal hState (Sum.inl ())
  have hPivotNeReal : (state (Sum.inl ()) (Sum.inl ())).re ≠ 0 :=
    ne_of_gt hPivotPositive
  have hPivotNeComplex :
      ((state (Sum.inl ()) (Sum.inl ())).re : ℂ) ≠ 0 := by
    exact_mod_cast hPivotNeReal
  simp only [complexSchurStep, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.inv_subsingleton,
    Matrix.diagonal_apply, Fintype.sum_unique, Ring.inverse_eq_inv]
  rw [hPivotEq]
  rw [← hUpperI, ← hUpperJ]
  simp only [Complex.ofReal_re, if_true, star_div₀, star_ofReal_eq,
    star_star]
  field_simp [hPivotNeComplex]

private theorem state_eq_fromBlocks {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ}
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

private theorem complexPosSemidef_of_zero_head {n : Nat}
    {state : Matrix (SchurIndex (n + 1)) (SchurIndex (n + 1)) ℂ}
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
        (0 : Matrix Unit Unit ℂ)
        (0 : Matrix Unit (SchurIndex n) ℂ)
        (0 : Matrix (SchurIndex n) Unit ℂ)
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
  simp only [dotProduct_zero, zero_add]
  have hStarComp : star (x ∘ Sum.inr) = star x ∘ Sum.inr := by
    funext i
    rfl
  rw [← hStarComp]
  exact hTailForm

/-- Whole-box soundness of an accepted exact recursive complex trace. -/
theorem Valid.posSemidef {n : Nat} {trace : ComplexIntervalLDLHTrace n}
    {box : RationalComplexMatrixBox (SchurIndex n)}
    (hValid : trace.Valid box)
    {state : Matrix (SchurIndex n) (SchurIndex n) ℂ}
    (hState : state.IsHermitian)
    (hContains : ComplexMatrixInBox state box) : state.PosSemidef := by
  induction trace with
  | nil =>
      have hZero : state = 0 := by
        ext i j
        exact PEmpty.elim i
      rw [hZero]
      exact Matrix.PosSemidef.zero
  | @zeroStep n pivot tailBox tail ih =>
      rcases hValid with
        ⟨_hOrdered, _hDiagonalReal, _hCompatible, hPivot, hPivotPoint,
          hPivotImag, hColumnBox, hRowBox, hTailBox, hTailValid⟩
      have hHeadZero : state (Sum.inl ()) (Sum.inl ()) = 0 := by
        apply Complex.ext
        · apply RationalInterval.point_zero_contains_eq_zero
          have hContainsHeadRe := (hContains (Sum.inl ()) (Sum.inl ())).1
          rw [← hPivot, hPivotPoint] at hContainsHeadRe
          exact hContainsHeadRe
        · apply RationalInterval.point_zero_contains_eq_zero
          have hContainsHeadIm := (hContains (Sum.inl ()) (Sum.inl ())).2
          rw [hPivotImag] at hContainsHeadIm
          exact hContainsHeadIm
      have hColumnZero : ∀ i, state (Sum.inr i) (Sum.inl ()) = 0 := by
        intro i
        apply RationalComplexInterval.zeroPoint_contains_eq_zero
        have hContainsColumn := hContains (Sum.inr i) (Sum.inl ())
        rw [hColumnBox i] at hContainsColumn
        exact hContainsColumn
      have hRowZero : ∀ i, state (Sum.inl ()) (Sum.inr i) = 0 := by
        intro i
        apply RationalComplexInterval.zeroPoint_contains_eq_zero
        have hContainsRow := hContains (Sum.inl ()) (Sum.inr i)
        rw [hRowBox i] at hContainsRow
        exact hContainsRow
      have hTailHermitian :
          (state.submatrix Sum.inr Sum.inr).IsHermitian := by
        rw [Matrix.IsHermitian.ext_iff]
        intro i j
        simpa using hState.apply (Sum.inr i) (Sum.inr j)
      have hTailContains :
          ComplexMatrixInBox (state.submatrix Sum.inr Sum.inr) tailBox := by
        intro i j
        rw [hTailBox i j]
        exact hContains (Sum.inr i) (Sum.inr j)
      have hTailPSD : (state.submatrix Sum.inr Sum.inr).PosSemidef :=
        ih hTailValid hTailHermitian hTailContains
      exact complexPosSemidef_of_zero_head hState hHeadZero
        hColumnZero hRowZero hTailPSD
  | @step n pivot multipliers schurBox tail ih =>
      rcases hValid with
        ⟨hOrdered, _hDiagonalReal, _hCompatible, hPivot,
          hPivotPositive, hMultipliers, hSchur, hTail⟩
      have hPivotContains : RationalIntervalContainsReal pivot
          (state (Sum.inl ()) (Sum.inl ())).re := by
        simpa only [hPivot] using (hContains (Sum.inl ()) (Sum.inl ())).1
      have hPivotLowerReal : (0 : ℝ) < (pivot.lower : ℝ) := by
        exact_mod_cast hPivotPositive
      have hPivotReal : 0 < (state (Sum.inl ()) (Sum.inl ())).re :=
        hPivotLowerReal.trans_le hPivotContains.1
      have hSchurContains :
          ComplexMatrixInBox (complexSchurStep state) schurBox :=
        complexSchurStep_in_box hOrdered hPivot hPivotPositive
          hMultipliers hSchur hContains
      have hSchurPSD : (complexSchurStep state).PosSemidef :=
        ih hTail (complexSchurStep_isHermitian hState) hSchurContains
      let A : Matrix Unit Unit ℂ :=
        Matrix.diagonal (fun _ => state (Sum.inl ()) (Sum.inl ()))
      let B : Matrix Unit (SchurIndex n) ℂ := state.submatrix Sum.inl Sum.inr
      let D : Matrix (SchurIndex n) (SchurIndex n) ℂ :=
        state.submatrix Sum.inr Sum.inr
      have hPivotEq := hermitian_diagonal_eq_ofReal hState (Sum.inl ())
      have hA : A.PosDef := by
        apply Matrix.PosDef.diagonal
        intro _
        rw [hPivotEq]
        exact Complex.zero_lt_real.mpr hPivotReal
      letI : Invertible A := hA.isUnit.invertible
      have hMatrixSchurPSD :
          (D - B.conjTranspose * A⁻¹ * B).PosSemidef := by
        simpa only [A, B, D] using (show
          (state.submatrix Sum.inr Sum.inr -
            (state.submatrix Sum.inl Sum.inr).conjTranspose *
              (Matrix.diagonal (fun _ : Unit =>
                state (Sum.inl ()) (Sum.inl ())))⁻¹ *
              state.submatrix Sum.inl Sum.inr).PosSemidef by
            rw [← complexSchurStep_eq_matrixSchur hState hPivotReal]
            exact hSchurPSD)
      have hBlocksPSD :
          (Matrix.fromBlocks A B B.conjTranspose D).PosSemidef :=
        (Matrix.PosDef.fromBlocks₁₁ B D hA).2 hMatrixSchurPSD
      rw [state_eq_fromBlocks hState]
      simpa only [A, B, D] using hBlocksPSD

end ComplexIntervalLDLHTrace

end Verification

end LeanPolar
