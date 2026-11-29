module

public import LeanPolar.Matrix.GramDiagonalResidual
public import LeanPolar.Verification.ConeEnclosure
public import LeanPolar.Verification.CovarianceConeEnclosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Dimension-generic Gram plus diagonal-residual enclosures

An exact-rational producer supplies a rectangular factor and a square interval
box.  The executable predicate requires every off-diagonal interval to equal
the corresponding Gram entry and every diagonal lower endpoint to dominate
its Gram entry.  Positive width is a separate certificate-policy condition,
not a premise of the reusable enclosure theorem.  The soundness theorem
quantifies over every exact-real matrix in the checked box; the checked
decomposition itself entails symmetry.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Exact-rational rectangular matrix supplied by an untrusted producer. -/
abbrev RationalGramFactor (n k : Type) := Matrix n k ℚ

/-- Exact rational entry of `factor * factorᵀ`. -/
def rationalGramEntry {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) (i j : n) : ℚ :=
  ∑ p, factor i p * factor j p

theorem rationalGramEntry_comm {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) (i j : n) :
    rationalGramEntry factor i j = rationalGramEntry factor j i := by
  simp only [rationalGramEntry]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

/-- Exact embedding of a rational factor into a real matrix. -/
noncomputable def rationalGramFactorToReal {n k : Type}
    (factor : RationalGramFactor n k) : Matrix n k ℝ :=
  fun i p => (factor i p : ℝ)

/-- The rational Gram computation used by the checker agrees exactly with the
real Gram matrix used by the theorem. -/
theorem rationalGramEntry_cast {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) (i j : n) :
    (rationalGramEntry factor i j : ℝ) =
      (rationalGramFactorToReal factor *
        (rationalGramFactorToReal factor).conjTranspose) i j := by
  simp [rationalGramEntry, rationalGramFactorToReal, Matrix.mul_apply]

/-- Box and Gram factor checked together by the generic enclosure interface. -/
structure RationalGramDiagonalEnclosure (n k : Type) where
  box : RationalMatrixBox n
  factor : RationalGramFactor n k

/-- The certificate must describe a genuinely non-point box. -/
def MatrixBoxHasPositiveWidth {n : Type} (box : RationalMatrixBox n) : Prop :=
  ∃ i j, (box i j).lower < (box i j).upper

instance {n : Type} [Fintype n] (box : RationalMatrixBox n) :
    Decidable (MatrixBoxHasPositiveWidth box) := by
  unfold MatrixBoxHasPositiveWidth
  infer_instance

/-- Exact-rational sufficient condition for a Gram matrix plus an unknown
nonnegative diagonal residual. -/
def GramDiagonalBoxSafe {n k : Type} [Fintype k]
    (data : RationalGramDiagonalEnclosure n k) : Prop :=
  MatrixBoxOrdered data.box ∧
    (∀ i j, i ≠ j →
      (data.box i j).lower = rationalGramEntry data.factor i j ∧
      (data.box i j).upper = rationalGramEntry data.factor i j) ∧
    (∀ i, rationalGramEntry data.factor i i ≤ (data.box i i).lower)

instance {n k : Type} [Fintype n] [Fintype k] [DecidableEq n]
    (data : RationalGramDiagonalEnclosure n k) :
    Decidable (GramDiagonalBoxSafe data) := by
  unfold GramDiagonalBoxSafe MatrixBoxOrdered
    RationalInterval.Ordered
  infer_instance

/-- Canonical exact-real member of an accepted Gram-diagonal box. -/
noncomputable def gramDiagonalBoxWitness {n k : Type} [Fintype k]
    [DecidableEq n] (data : RationalGramDiagonalEnclosure n k) :
    Matrix n n ℝ :=
  fun i j =>
    if i = j then ((data.box i i).lower : ℝ)
    else (rationalGramEntry data.factor i j : ℝ)

theorem gramDiagonalBoxWitness_isHermitian {n k : Type} [Fintype k]
    [DecidableEq n] (data : RationalGramDiagonalEnclosure n k) :
    (gramDiagonalBoxWitness data).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [gramDiagonalBoxWitness]
  · simp [gramDiagonalBoxWitness, hij, Ne.symm hij,
      rationalGramEntry_comm data.factor]

/-- The canonical lower-endpoint witness belongs to every safe box. -/
theorem gramDiagonalBoxWitness_in_box {n k : Type} [Fintype k]
    [DecidableEq n] {data : RationalGramDiagonalEnclosure n k}
    (hSafe : GramDiagonalBoxSafe data) :
    RealMatrixInBox (gramDiagonalBoxWitness data) data.box := by
  rcases hSafe with ⟨hOrdered, hOffDiagonal, _hDiagonal⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [gramDiagonalBoxWitness] using
      rationalInterval_lower_mem_real (hOrdered i i)
  · rcases hOffDiagonal i j hij with ⟨hLower, hUpper⟩
    constructor
    · simp [gramDiagonalBoxWitness, hij, hLower]
    · simp [gramDiagonalBoxWitness, hij, hUpper]

/-- Every safe box has a concrete exact-real member. -/
theorem gramDiagonalBoxSafe_nonempty {n k : Type} [Fintype k]
    [DecidableEq n] {data : RationalGramDiagonalEnclosure n k}
    (hSafe : GramDiagonalBoxSafe data) :
    ∃ state, RealMatrixInBox state data.box :=
  ⟨gramDiagonalBoxWitness data, gramDiagonalBoxWitness_in_box hSafe⟩

/-- Canonical member using diagonal upper endpoints. -/
noncomputable def gramDiagonalBoxUpperWitness {n k : Type} [Fintype k]
    [DecidableEq n] (data : RationalGramDiagonalEnclosure n k) :
    Matrix n n ℝ :=
  fun i j =>
    if i = j then ((data.box i i).upper : ℝ)
    else (rationalGramEntry data.factor i j : ℝ)

theorem gramDiagonalBoxUpperWitness_in_box {n k : Type} [Fintype k]
    [DecidableEq n] {data : RationalGramDiagonalEnclosure n k}
    (hSafe : GramDiagonalBoxSafe data) :
    RealMatrixInBox (gramDiagonalBoxUpperWitness data) data.box := by
  rcases hSafe with ⟨hOrdered, hOffDiagonal, _hDiagonal⟩
  intro i j
  by_cases hij : i = j
  · subst j
    constructor
    · simp only [gramDiagonalBoxUpperWitness, if_pos]
      exact_mod_cast hOrdered i i
    · simp [gramDiagonalBoxUpperWitness]
  · rcases hOffDiagonal i j hij with ⟨hLower, hUpper⟩
    constructor
    · simp [gramDiagonalBoxUpperWitness, hij, hLower]
    · simp [gramDiagonalBoxUpperWitness, hij, hUpper]

/-- Positive box width for a safe Gram-diagonal enclosure yields two distinct
contained matrices; this is stronger than mere nonemptiness. -/
theorem gramDiagonalBoxSafe_nonsingleton {n k : Type} [Fintype k]
    [DecidableEq n] {data : RationalGramDiagonalEnclosure n k}
    (hSafe : GramDiagonalBoxSafe data)
    (hWidth : MatrixBoxHasPositiveWidth data.box) :
    ∃ left right,
      RealMatrixInBox left data.box ∧
      RealMatrixInBox right data.box ∧ left ≠ right := by
  rcases hWidth with ⟨i, j, hWidth⟩
  have hij : i = j := by
    by_contra hne
    rcases hSafe.2.1 i j hne with ⟨hLower, hUpper⟩
    rw [hLower, hUpper] at hWidth
    exact (lt_irrefl _ hWidth)
  subst j
  refine ⟨gramDiagonalBoxWitness data, gramDiagonalBoxUpperWitness data,
    gramDiagonalBoxWitness_in_box hSafe,
    gramDiagonalBoxUpperWitness_in_box hSafe, ?_⟩
  intro hEqual
  have hEntry := congrFun (congrFun hEqual i) i
  simp [gramDiagonalBoxWitness, gramDiagonalBoxUpperWitness] at hEntry
  exact (ne_of_lt hWidth) hEntry

/-- The exact-real diagonal residual represented by one contained state. -/
noncomputable def gramDiagonalResidual {n k : Type} [Fintype k]
    (data : RationalGramDiagonalEnclosure n k) (state : Matrix n n ℝ) :
    n → ℝ :=
  fun i => state i i - (rationalGramEntry data.factor i i : ℝ)

theorem state_eq_gram_add_diagonal {n k : Type} [Fintype k]
    [DecidableEq n] {data : RationalGramDiagonalEnclosure n k}
    {state : Matrix n n ℝ}
    (hInBox : RealMatrixInBox state data.box)
    (hOffDiagonal : ∀ i j, i ≠ j →
      (data.box i j).lower = rationalGramEntry data.factor i j ∧
      (data.box i j).upper = rationalGramEntry data.factor i j) :
    state = rationalGramFactorToReal data.factor *
        (rationalGramFactorToReal data.factor).conjTranspose +
      Matrix.diagonal (gramDiagonalResidual data state) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.add_apply, Matrix.diagonal_apply_eq]
    rw [← rationalGramEntry_cast data.factor i i]
    simp [gramDiagonalResidual]
  · rcases hOffDiagonal i j hij with ⟨hLower, hUpper⟩
    have hEntry : state i j = (rationalGramEntry data.factor i j : ℝ) := by
      apply le_antisymm
      · simpa [hUpper] using (hInBox i j).2
      · simpa [hLower] using (hInBox i j).1
    rw [hEntry, rationalGramEntry_cast]
    simp [Matrix.diagonal, hij]

/-- Every exact-real matrix in a safe Gram-diagonal box is PSD.  No external
symmetry premise is needed because box membership and the checked point
off-diagonals imply the Gram-plus-diagonal decomposition. -/
theorem gramDiagonalBoxSafe_posSemidef {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k]
    {data : RationalGramDiagonalEnclosure n k} {state : Matrix n n ℝ}
    (hSafe : GramDiagonalBoxSafe data)
    (hContains : RealMatrixInBox state data.box) :
    state.PosSemidef := by
  rcases hSafe with ⟨_hOrdered, hOffDiagonal, hDiagonal⟩
  have hResidual : ∀ i, 0 ≤ gramDiagonalResidual data state i := by
    intro i
    have hGramLower :
        (rationalGramEntry data.factor i i : ℝ) ≤
          ((data.box i i).lower : ℝ) := by
      exact_mod_cast hDiagonal i
    have hBoxLower := (hContains i i).1
    dsimp [gramDiagonalResidual]
    linarith
  rw [state_eq_gram_add_diagonal hContains hOffDiagonal]
  exact MatrixTheory.posSemidef_gram_add_nonnegative_diagonal
    (rationalGramFactorToReal data.factor)
    (gramDiagonalResidual data state) hResidual

/-- Generic real PSD cone for square matrices of one finite dimension. -/
noncomputable def realMatrixPSDCone (n : Type) [Fintype n] :
    ConvexCone ℝ (Matrix n n ℝ) where
  carrier := {A | A.PosSemidef}
  smul_mem' _scale hScale _ hPSD := hPSD.smul hScale.le
  add_mem' _ hLeft _ hRight := hLeft.add hRight

@[simp]
theorem mem_realMatrixPSDCone {n : Type} [Fintype n]
    {A : Matrix n n ℝ} :
    A ∈ realMatrixPSDCone n ↔ A.PosSemidef := Iff.rfl

/-- Executable exact-rational decision for the Gram-diagonal format. -/
def gramDiagonalBoxDecision (n k : Type) [Fintype n] [DecidableEq n]
    [Fintype k] : ConeEnclosureDecision (RationalGramDiagonalEnclosure n k) where
  Safe := GramDiagonalBoxSafe
  safeDecidable := fun _ => inferInstance

/-- Dimension-generic cone-enclosure instance. -/
noncomputable def gramDiagonalBoxEnclosure (n k : Type) [Fintype n]
    [DecidableEq n] [Fintype k] :
    ConeEnclosureSpec (Matrix n n ℝ) (RationalGramDiagonalEnclosure n k)
      (gramDiagonalBoxDecision n k) where
  cone := realMatrixPSDCone n
  Contains data state := RealMatrixInBox state data.box
  safe_sound := by
    intro data state hSafe hContains
    rw [mem_realMatrixPSDCone]
    exact gramDiagonalBoxSafe_posSemidef hSafe hContains

end Verification

end LeanPolar
