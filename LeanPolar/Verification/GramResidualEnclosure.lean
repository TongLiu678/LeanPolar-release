module

public import LeanPolar.Matrix.DiagonalDominance
public import LeanPolar.Verification.GramDiagonalEnclosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Gram plus checked PSD-residual enclosures

An untrusted producer supplies a rational factor, a target matrix box and a
residual matrix box.  The checker recomputes the exact Gram entries, checks
that the target endpoints are the corresponding Gram entry plus residual
endpoint, and proves the residual PSD by symmetric row-wise diagonal
dominance.  Axis-aligned boxes cannot encode symmetry by themselves, so the
soundness theorem quantifies over symmetric exact-real matrices in the target
box.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Every mirrored pair of intervals has a common exact-rational point. -/
def MatrixBoxSymmetryCompatible {n : Type} (box : RationalMatrixBox n) : Prop :=
  ∀ i j, rationalIntervalsOverlap (box i j) (box j i)

instance {n : Type} [Fintype n] (box : RationalMatrixBox n) :
    Decidable (MatrixBoxSymmetryCompatible box) := by
  unfold MatrixBoxSymmetryCompatible rationalIntervalsOverlap
  infer_instance

/-- At least one diagonal interval contains two distinct rational values. -/
def MatrixBoxHasPositiveDiagonalWidth {n : Type}
    (box : RationalMatrixBox n) : Prop :=
  ∃ i, (box i i).lower < (box i i).upper

instance {n : Type} [Fintype n] (box : RationalMatrixBox n) :
    Decidable (MatrixBoxHasPositiveDiagonalWidth box) := by
  unfold MatrixBoxHasPositiveDiagonalWidth
  infer_instance

/-- Canonical symmetric member obtained from the lower endpoint of every
mirrored interval intersection. -/
noncomputable def symmetricMatrixBoxWitness {n : Type}
    (box : RationalMatrixBox n) : Matrix n n ℝ :=
  fun i j =>
    (rationalOverlapRepresentative (box i j) (box j i) : ℝ)

theorem symmetricMatrixBoxWitness_isHermitian {n : Type}
    (box : RationalMatrixBox n) :
    (symmetricMatrixBoxWitness box).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp [symmetricMatrixBoxWitness, rationalOverlapRepresentative, max_comm]

theorem symmetricMatrixBoxWitness_in_box {n : Type}
    {box : RationalMatrixBox n}
    (hCompatible : MatrixBoxSymmetryCompatible box) :
    RealMatrixInBox (symmetricMatrixBoxWitness box) box := by
  intro i j
  exact rationalOverlapRepresentative_mem_left_real (hCompatible i j)

/-- Symmetric member using the upper diagonal endpoints and the same canonical
off-diagonal intersection representatives. -/
noncomputable def symmetricMatrixBoxUpperDiagonalWitness {n : Type}
    [DecidableEq n] (box : RationalMatrixBox n) : Matrix n n ℝ :=
  fun i j =>
    if i = j then ((box i i).upper : ℝ)
    else (rationalOverlapRepresentative (box i j) (box j i) : ℝ)

theorem symmetricMatrixBoxUpperDiagonalWitness_isHermitian {n : Type}
    [DecidableEq n] (box : RationalMatrixBox n) :
    (symmetricMatrixBoxUpperDiagonalWitness box).IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  by_cases hij : i = j
  · subst j
    simp [symmetricMatrixBoxUpperDiagonalWitness]
  · simp [symmetricMatrixBoxUpperDiagonalWitness, hij, Ne.symm hij,
      rationalOverlapRepresentative, max_comm]

theorem symmetricMatrixBoxUpperDiagonalWitness_in_box {n : Type}
    [DecidableEq n] {box : RationalMatrixBox n}
    (hOrdered : MatrixBoxOrdered box)
    (hCompatible : MatrixBoxSymmetryCompatible box) :
    RealMatrixInBox (symmetricMatrixBoxUpperDiagonalWitness box) box := by
  intro i j
  by_cases hij : i = j
  · subst j
    constructor
    · simp only [symmetricMatrixBoxUpperDiagonalWitness, if_pos]
      exact_mod_cast hOrdered i i
    · simp [symmetricMatrixBoxUpperDiagonalWitness]
  · simpa [symmetricMatrixBoxUpperDiagonalWitness, hij] using
      rationalOverlapRepresentative_mem_left_real (hCompatible i j)

/-- Exact-rational sufficient condition for every symmetric real matrix in a
box to be PSD by weak row-wise diagonal dominance. -/
def SymmetricDiagonalDominanceBoxSafe {n : Type} [Fintype n]
    [DecidableEq n] (box : RationalMatrixBox n) : Prop :=
  MatrixBoxOrdered box ∧
    MatrixBoxSymmetryCompatible box ∧
    ∀ i,
      ∑ j ∈ Finset.univ.erase i, rationalIntervalAbsUpper (box i j) ≤
        (box i i).lower

instance {n : Type} [Fintype n] [DecidableEq n]
    (box : RationalMatrixBox n) :
    Decidable (SymmetricDiagonalDominanceBoxSafe box) := by
  unfold SymmetricDiagonalDominanceBoxSafe MatrixBoxOrdered
    RationalInterval.Ordered MatrixBoxSymmetryCompatible
    rationalIntervalsOverlap
  infer_instance

/-- Every safe residual box has a concrete symmetric exact-real member. -/
theorem symmetricDiagonalDominanceBoxSafe_nonempty {n : Type}
    [Fintype n] [DecidableEq n] {box : RationalMatrixBox n}
    (hSafe : SymmetricDiagonalDominanceBoxSafe box) :
    ∃ state, SymmetricRealMatrixInBox state box := by
  exact ⟨symmetricMatrixBoxWitness box,
    symmetricMatrixBoxWitness_isHermitian box,
    symmetricMatrixBoxWitness_in_box hSafe.2.1⟩

/-- Positive diagonal width yields two distinct symmetric exact-real matrices
in a safe box. -/
theorem symmetricDiagonalDominanceBoxSafe_nonsingleton {n : Type}
    [Fintype n] [DecidableEq n] {box : RationalMatrixBox n}
    (hSafe : SymmetricDiagonalDominanceBoxSafe box)
    (hWidth : MatrixBoxHasPositiveDiagonalWidth box) :
    ∃ left right,
      SymmetricRealMatrixInBox left box ∧
      SymmetricRealMatrixInBox right box ∧ left ≠ right := by
  rcases hWidth with ⟨i, hWidth⟩
  refine ⟨symmetricMatrixBoxWitness box,
    symmetricMatrixBoxUpperDiagonalWitness box,
    ⟨symmetricMatrixBoxWitness_isHermitian box,
      symmetricMatrixBoxWitness_in_box hSafe.2.1⟩,
    ⟨symmetricMatrixBoxUpperDiagonalWitness_isHermitian box,
      symmetricMatrixBoxUpperDiagonalWitness_in_box hSafe.1 hSafe.2.1⟩, ?_⟩
  intro hEqual
  have hEntry := congrFun (congrFun hEqual i) i
  simp [symmetricMatrixBoxWitness,
    symmetricMatrixBoxUpperDiagonalWitness,
    rationalOverlapRepresentative] at hEntry
  exact (ne_of_lt hWidth) hEntry

/-- Every symmetric exact-real member of a safe residual box is PSD. -/
theorem symmetricDiagonalDominanceBoxSafe_posSemidef {n : Type}
    [Fintype n] [DecidableEq n] {box : RationalMatrixBox n}
    {state : Matrix n n ℝ}
    (hSafe : SymmetricDiagonalDominanceBoxSafe box)
    (hContains : SymmetricRealMatrixInBox state box) :
    state.PosSemidef := by
  rcases hSafe with ⟨_hOrdered, _hCompatible, hRowsRat⟩
  rcases hContains with ⟨hHermitian, hInBox⟩
  apply MatrixTheory.posSemidef_of_hermitian_row_diagonalDominance hHermitian
  intro i
  calc
    ∑ j ∈ Finset.univ.erase i, ‖state i j‖ ≤
        ∑ j ∈ Finset.univ.erase i,
          (rationalIntervalAbsUpper (box i j) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _hj
      simpa [Real.norm_eq_abs] using
        abs_le_rationalIntervalAbsUpper_real (hInBox i j)
    _ ≤ ((box i i).lower : ℝ) := by exact_mod_cast hRowsRat i
    _ ≤ state i i := (hInBox i i).1

/-- Target box, supplied exact-rational factor and checked PSD residual box. -/
structure RationalGramResidualEnclosure (n k : Type) where
  box : RationalMatrixBox n
  factor : RationalGramFactor n k
  residualBox : RationalMatrixBox n

/-- The checker binds each target endpoint exactly to the recomputed Gram
entry plus the corresponding residual endpoint. -/
def GramResidualTargetBound {n k : Type} [Fintype k]
    (data : RationalGramResidualEnclosure n k) : Prop :=
  ∀ i j,
    (data.box i j).lower =
        rationalGramEntry data.factor i j + (data.residualBox i j).lower ∧
    (data.box i j).upper =
        rationalGramEntry data.factor i j + (data.residualBox i j).upper

instance {n k : Type} [Fintype n] [Fintype k]
    (data : RationalGramResidualEnclosure n k) :
    Decidable (GramResidualTargetBound data) := by
  unfold GramResidualTargetBound
  infer_instance

/-- Executable exact-rational sufficient condition for a Gram matrix plus an
unknown symmetric diagonally-dominant PSD residual. -/
def GramResidualBoxSafe {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] (data : RationalGramResidualEnclosure n k) : Prop :=
  MatrixBoxOrdered data.box ∧
    SymmetricDiagonalDominanceBoxSafe data.residualBox ∧
    GramResidualTargetBound data

instance {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (data : RationalGramResidualEnclosure n k) :
    Decidable (GramResidualBoxSafe data) := by
  unfold GramResidualBoxSafe
  infer_instance

/-- Exact real Gram matrix associated with the supplied rational factor. -/
noncomputable def rationalGramMatrix {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) : Matrix n n ℝ :=
  rationalGramFactorToReal factor *
    (rationalGramFactorToReal factor).conjTranspose

theorem rationalGramMatrix_apply {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) (i j : n) :
    rationalGramMatrix factor i j = (rationalGramEntry factor i j : ℝ) := by
  exact (rationalGramEntry_cast factor i j).symm

/-- Add one exact-real residual matrix to the supplied Gram matrix. -/
noncomputable def gramAddResidual {n k : Type} [Fintype k]
    (data : RationalGramResidualEnclosure n k)
    (residual : Matrix n n ℝ) : Matrix n n ℝ :=
  rationalGramMatrix data.factor + residual

theorem gramAddResidual_isHermitian {n k : Type} [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    {residual : Matrix n n ℝ} (hResidual : residual.IsHermitian) :
    (gramAddResidual data residual).IsHermitian := by
  exact (Matrix.isHermitian_mul_conjTranspose_self
    (rationalGramFactorToReal data.factor)).add hResidual

theorem gramAddResidual_in_target_box {n k : Type} [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    {residual : Matrix n n ℝ}
    (hBound : GramResidualTargetBound data)
    (hResidual : RealMatrixInBox residual data.residualBox) :
    RealMatrixInBox (gramAddResidual data residual) data.box := by
  intro i j
  rcases hBound i j with ⟨hLower, hUpper⟩
  have hGram := rationalGramMatrix_apply data.factor i j
  have hLowerReal :
      ((data.box i j).lower : ℝ) =
        (rationalGramEntry data.factor i j : ℝ) +
          ((data.residualBox i j).lower : ℝ) := by
    exact_mod_cast hLower
  have hUpperReal :
      ((data.box i j).upper : ℝ) =
        (rationalGramEntry data.factor i j : ℝ) +
          ((data.residualBox i j).upper : ℝ) := by
    exact_mod_cast hUpper
  rcases hResidual i j with ⟨hResidualLower, hResidualUpper⟩
  constructor <;>
    simp only [gramAddResidual, Matrix.add_apply, hGram] <;> linarith

/-- Every accepted enclosure has a concrete symmetric target member. -/
theorem gramResidualBoxSafe_nonempty {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    (hSafe : GramResidualBoxSafe data) :
    ∃ state, SymmetricRealMatrixInBox state data.box := by
  rcases symmetricDiagonalDominanceBoxSafe_nonempty hSafe.2.1 with
    ⟨residual, hResidualHermitian, hResidualInBox⟩
  exact ⟨gramAddResidual data residual,
    gramAddResidual_isHermitian hResidualHermitian,
    gramAddResidual_in_target_box hSafe.2.2 hResidualInBox⟩

/-- Positive diagonal width in the residual box yields two distinct symmetric
target matrices. -/
theorem gramResidualBoxSafe_nonsingleton {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    (hSafe : GramResidualBoxSafe data)
    (hWidth : MatrixBoxHasPositiveDiagonalWidth data.residualBox) :
    ∃ left right,
      SymmetricRealMatrixInBox left data.box ∧
      SymmetricRealMatrixInBox right data.box ∧ left ≠ right := by
  rcases symmetricDiagonalDominanceBoxSafe_nonsingleton hSafe.2.1 hWidth with
    ⟨leftResidual, rightResidual, hLeft, hRight, hDifferent⟩
  refine ⟨gramAddResidual data leftResidual,
    gramAddResidual data rightResidual,
    ⟨gramAddResidual_isHermitian hLeft.1,
      gramAddResidual_in_target_box hSafe.2.2 hLeft.2⟩,
    ⟨gramAddResidual_isHermitian hRight.1,
      gramAddResidual_in_target_box hSafe.2.2 hRight.2⟩, ?_⟩
  intro hEqual
  apply hDifferent
  exact add_left_cancel hEqual

/-- Residual obtained by subtracting the exact supplied Gram matrix. -/
noncomputable def gramResidualMatrix {n k : Type} [Fintype k]
    (data : RationalGramResidualEnclosure n k)
    (state : Matrix n n ℝ) : Matrix n n ℝ :=
  state - rationalGramMatrix data.factor

theorem gramResidualMatrix_isHermitian {n k : Type} [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    {state : Matrix n n ℝ} (hState : state.IsHermitian) :
    (gramResidualMatrix data state).IsHermitian := by
  exact hState.sub <| Matrix.isHermitian_mul_conjTranspose_self
    (rationalGramFactorToReal data.factor)

theorem gramResidualMatrix_in_box {n k : Type} [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    {state : Matrix n n ℝ}
    (hBound : GramResidualTargetBound data)
    (hState : RealMatrixInBox state data.box) :
    RealMatrixInBox (gramResidualMatrix data state) data.residualBox := by
  intro i j
  rcases hBound i j with ⟨hLower, hUpper⟩
  have hGram := rationalGramMatrix_apply data.factor i j
  have hLowerReal :
      ((data.box i j).lower : ℝ) =
        (rationalGramEntry data.factor i j : ℝ) +
          ((data.residualBox i j).lower : ℝ) := by
    exact_mod_cast hLower
  have hUpperReal :
      ((data.box i j).upper : ℝ) =
        (rationalGramEntry data.factor i j : ℝ) +
          ((data.residualBox i j).upper : ℝ) := by
    exact_mod_cast hUpper
  rcases hState i j with ⟨hStateLower, hStateUpper⟩
  constructor <;>
    simp only [gramResidualMatrix, Matrix.sub_apply, hGram] <;> linarith

theorem state_eq_gram_add_residual {n k : Type} [Fintype k]
    (data : RationalGramResidualEnclosure n k)
    (state : Matrix n n ℝ) :
    state = rationalGramMatrix data.factor + gramResidualMatrix data state := by
  simp [gramResidualMatrix]

/-- Every symmetric exact-real target matrix in a safe enclosure is PSD. -/
theorem gramResidualBoxSafe_posSemidef {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k]
    {data : RationalGramResidualEnclosure n k}
    {state : Matrix n n ℝ}
    (hSafe : GramResidualBoxSafe data)
    (hContains : SymmetricRealMatrixInBox state data.box) :
    state.PosSemidef := by
  have hResidualHermitian :
      (gramResidualMatrix data state).IsHermitian :=
    gramResidualMatrix_isHermitian hContains.1
  have hResidualInBox :
      RealMatrixInBox (gramResidualMatrix data state) data.residualBox :=
    gramResidualMatrix_in_box hSafe.2.2 hContains.2
  have hResidualPSD : (gramResidualMatrix data state).PosSemidef :=
    symmetricDiagonalDominanceBoxSafe_posSemidef hSafe.2.1
      ⟨hResidualHermitian, hResidualInBox⟩
  rw [state_eq_gram_add_residual data state]
  exact (Matrix.posSemidef_self_mul_conjTranspose
    (rationalGramFactorToReal data.factor)).add hResidualPSD

/-- Executable exact-rational decision for the Gram-plus-PSD-residual format. -/
def gramResidualBoxDecision (n k : Type) [Fintype n] [DecidableEq n]
    [Fintype k] : ConeEnclosureDecision (RationalGramResidualEnclosure n k) where
  Safe := GramResidualBoxSafe
  safeDecidable := fun _ => inferInstance

/-- Dimension-generic PSD-cone enclosure with explicit symmetry containment. -/
noncomputable def gramResidualBoxEnclosure (n k : Type) [Fintype n]
    [DecidableEq n] [Fintype k] :
    ConeEnclosureSpec (Matrix n n ℝ) (RationalGramResidualEnclosure n k)
      (gramResidualBoxDecision n k) where
  cone := realMatrixPSDCone n
  Contains data state := SymmetricRealMatrixInBox state data.box
  safe_sound := by
    intro data state hSafe hContains
    rw [mem_realMatrixPSDCone]
    exact gramResidualBoxSafe_posSemidef hSafe hContains

end Verification

end LeanPolar
