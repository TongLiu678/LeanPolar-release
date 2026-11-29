module

public import LeanPolar.Cone.Covariance
public import LeanPolar.Verification.ConeEnclosure
public import LeanPolar.Verification.Certificate
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-rational box certificates for real `3 x 3` covariance matrices

The executable checker uses rational interval endpoints.  Its soundness
theorem quantifies over every exact-real Hermitian matrix contained in an
accepted box.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Largest endpoint magnitude, kept local to the generic matrix-enclosure
path so this independent domain does not import a Stokes reconstruction
certificate module. -/
def rationalIntervalAbsUpper (interval : RationalInterval) : ℚ :=
  max |interval.lower| |interval.upper|

/-- Exact-real interval membership used by the matrix enclosure. -/
def RationalIntervalContainsReal (interval : RationalInterval) (value : ℝ) : Prop :=
  (interval.lower : ℝ) ≤ value ∧ value ≤ (interval.upper : ℝ)

theorem abs_le_rationalIntervalAbsUpper_real
    {interval : RationalInterval} {value : ℝ}
    (hValue : RationalIntervalContainsReal interval value) :
    |value| ≤ (rationalIntervalAbsUpper interval : ℝ) := by
  have hLower :
      |(interval.lower : ℝ)| ≤ (rationalIntervalAbsUpper interval : ℝ) := by
    norm_cast
    exact le_max_left _ _
  have hUpper :
      |(interval.upper : ℝ)| ≤ (rationalIntervalAbsUpper interval : ℝ) := by
    norm_cast
    exact le_max_right _ _
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg hLower) <|
      le_trans (neg_abs_le (interval.lower : ℝ)) hValue.1
  · exact le_trans hValue.2 <|
      le_trans (le_abs_self (interval.upper : ℝ)) hUpper

/-- Closed rational interval with an exact center and radius for matrix
certificate fixtures and untrusted producers. -/
def rationalCenteredInterval (center radius : ℚ) : RationalInterval :=
  ⟨center - radius, center + radius⟩

/-- Axis-aligned rational interval enclosure of a square real matrix. -/
abbrev RationalMatrixBox (n : Type) := Matrix n n RationalInterval

/-- Componentwise exact-real containment in a rational matrix box. -/
def RealMatrixInBox {n : Type} (A : Matrix n n ℝ)
    (box : RationalMatrixBox n) : Prop :=
  ∀ i j, RationalIntervalContainsReal (box i j) (A i j)

/-- Matrix-box containment used by the covariance cone: componentwise bounds
plus the coupled Hermitian/symmetry condition that an axis-aligned box cannot
encode by itself. -/
def SymmetricRealMatrixInBox {n : Type} (A : Matrix n n ℝ)
    (box : RationalMatrixBox n) : Prop :=
  A.IsHermitian ∧ RealMatrixInBox A box

/-- Every interval in a matrix box has ordered endpoints. -/
def MatrixBoxOrdered {n : Type} (box : RationalMatrixBox n) : Prop :=
  ∀ i j, (box i j).Ordered

instance {n : Type} [Fintype n] [DecidableEq n]
    (box : RationalMatrixBox n) : Decidable (MatrixBoxOrdered box) := by
  unfold MatrixBoxOrdered RationalInterval.Ordered
  infer_instance

abbrev RationalCovarianceBox3 := RationalMatrixBox (Fin 3)

/-- Two rational intervals have a common rational (and hence real) point. -/
def rationalIntervalsOverlap (left right : RationalInterval) : Prop :=
  max left.lower right.lower ≤ min left.upper right.upper

instance (left right : RationalInterval) :
    Decidable (rationalIntervalsOverlap left right) := by
  unfold rationalIntervalsOverlap
  infer_instance

/-- Canonical rational value chosen from two overlapping intervals. -/
def rationalOverlapRepresentative (left right : RationalInterval) : ℚ :=
  max left.lower right.lower

theorem rationalInterval_lower_mem_real {interval : RationalInterval}
    (hOrdered : interval.Ordered) :
    RationalIntervalContainsReal interval (interval.lower : ℝ) := by
  constructor
  · rfl
  · exact_mod_cast hOrdered

theorem rationalOverlapRepresentative_mem_left_real
    {left right : RationalInterval}
    (hOverlap : rationalIntervalsOverlap left right) :
    RationalIntervalContainsReal left
      (rationalOverlapRepresentative left right : ℝ) := by
  constructor
  · exact_mod_cast le_max_left left.lower right.lower
  · exact_mod_cast hOverlap.trans (min_le_left left.upper right.upper)

theorem rationalOverlapRepresentative_mem_right_real
    {left right : RationalInterval}
    (hOverlap : rationalIntervalsOverlap left right) :
    RationalIntervalContainsReal right
      (rationalOverlapRepresentative left right : ℝ) := by
  constructor
  · exact_mod_cast le_max_right left.lower right.lower
  · exact_mod_cast hOverlap.trans (min_le_right left.upper right.upper)

/-- The three mirrored off-diagonal interval pairs can represent symmetric
entries.  This prevents certificates whose real containment relation is empty
solely because `A i j = A j i` cannot be met. -/
def MatrixBoxSymmetryCompatible3 (box : RationalCovarianceBox3) : Prop :=
  rationalIntervalsOverlap (box 0 1) (box 1 0) ∧
    rationalIntervalsOverlap (box 0 2) (box 2 0) ∧
    rationalIntervalsOverlap (box 1 2) (box 2 1)

instance (box : RationalCovarianceBox3) :
    Decidable (MatrixBoxSymmetryCompatible3 box) := by
  unfold MatrixBoxSymmetryCompatible3
  infer_instance

/-- Canonical symmetric exact-real matrix represented by a compatible box. -/
noncomputable def covarianceBoxWitness3
    (box : RationalCovarianceBox3) : Covariance3 := !![
  ((box 0 0).lower : ℝ),
    (rationalOverlapRepresentative (box 0 1) (box 1 0) : ℝ),
    (rationalOverlapRepresentative (box 0 2) (box 2 0) : ℝ);
  (rationalOverlapRepresentative (box 0 1) (box 1 0) : ℝ),
    ((box 1 1).lower : ℝ),
    (rationalOverlapRepresentative (box 1 2) (box 2 1) : ℝ);
  (rationalOverlapRepresentative (box 0 2) (box 2 0) : ℝ),
    (rationalOverlapRepresentative (box 1 2) (box 2 1) : ℝ),
    ((box 2 2).lower : ℝ)
]

/-- Exact-rational sufficient condition for every symmetric real matrix in the
box to be positive semidefinite. -/
def CovarianceBoxSafe3 (box : RationalCovarianceBox3) : Prop :=
  MatrixBoxOrdered box ∧
    MatrixBoxSymmetryCompatible3 box ∧
    rationalIntervalAbsUpper (box 0 1) +
      rationalIntervalAbsUpper (box 0 2) ≤ (box 0 0).lower ∧
    rationalIntervalAbsUpper (box 1 0) +
      rationalIntervalAbsUpper (box 1 2) ≤ (box 1 1).lower ∧
    rationalIntervalAbsUpper (box 2 0) +
      rationalIntervalAbsUpper (box 2 1) ≤ (box 2 2).lower

instance (box : RationalCovarianceBox3) : Decidable (CovarianceBoxSafe3 box) := by
  unfold CovarianceBoxSafe3
  infer_instance

/-- Every accepted covariance box has a concrete symmetric exact-real member;
soundness cannot succeed merely because its containment relation is empty. -/
theorem covarianceBoxSafe3_nonempty {box : RationalCovarianceBox3}
    (hSafe : CovarianceBoxSafe3 box) :
    ∃ state, SymmetricRealMatrixInBox state box := by
  rcases hSafe with ⟨hOrdered, hCompatible, _hRows⟩
  rcases hCompatible with ⟨h01, h02, h12⟩
  refine ⟨covarianceBoxWitness3 box, ?_, ?_⟩
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [covarianceBoxWitness3]
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [covarianceBoxWitness3] using
        rationalInterval_lower_mem_real (hOrdered 0 0)
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_left_real h01
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_left_real h02
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_right_real h01
    · simpa [covarianceBoxWitness3] using
        rationalInterval_lower_mem_real (hOrdered 1 1)
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_left_real h12
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_right_real h02
    · simpa [covarianceBoxWitness3] using
        rationalOverlapRepresentative_mem_right_real h12
    · simpa [covarianceBoxWitness3] using
        rationalInterval_lower_mem_real (hOrdered 2 2)

/-- Executable covariance-box decision in exact rational arithmetic. -/
def covarianceBoxDecision3 : ConeEnclosureDecision RationalCovarianceBox3 where
  Safe := CovarianceBoxSafe3
  safeDecidable := fun _ => inferInstance

/-- Generic cone-enclosure instance for exact-real symmetric covariance
matrices inside rational boxes. -/
noncomputable def covarianceBoxEnclosure3 :
    ConeEnclosureSpec Covariance3 RationalCovarianceBox3 covarianceBoxDecision3 where
  cone := covariancePSDCone3
  Contains box state := SymmetricRealMatrixInBox state box
  safe_sound := by
    intro box state hSafe hContains
    rcases hSafe with
      ⟨_hOrdered, _hSymmetryCompatible, hRow0Rat, hRow1Rat, hRow2Rat⟩
    rcases hContains with ⟨hHermitian, hInBox⟩
    have hRow0Real :
        (rationalIntervalAbsUpper (box 0 1) : ℝ) +
          (rationalIntervalAbsUpper (box 0 2) : ℝ) ≤
          ((box 0 0).lower : ℝ) := by
      exact_mod_cast hRow0Rat
    have hRow1Real :
        (rationalIntervalAbsUpper (box 1 0) : ℝ) +
          (rationalIntervalAbsUpper (box 1 2) : ℝ) ≤
          ((box 1 1).lower : ℝ) := by
      exact_mod_cast hRow1Rat
    have hRow2Real :
        (rationalIntervalAbsUpper (box 2 0) : ℝ) +
          (rationalIntervalAbsUpper (box 2 1) : ℝ) ≤
          ((box 2 2).lower : ℝ) := by
      exact_mod_cast hRow2Rat
    have hAbs01 := abs_le_rationalIntervalAbsUpper_real (hInBox 0 1)
    have hAbs02 := abs_le_rationalIntervalAbsUpper_real (hInBox 0 2)
    have hAbs10 := abs_le_rationalIntervalAbsUpper_real (hInBox 1 0)
    have hAbs12 := abs_le_rationalIntervalAbsUpper_real (hInBox 1 2)
    have hAbs20 := abs_le_rationalIntervalAbsUpper_real (hInBox 2 0)
    have hAbs21 := abs_le_rationalIntervalAbsUpper_real (hInBox 2 1)
    have hDiag0 := (hInBox 0 0).1
    have hDiag1 := (hInBox 1 1).1
    have hDiag2 := (hInBox 2 2).1
    rw [mem_covariancePSDCone3]
    apply MatrixTheory.posSemidef_of_symmetric_diagonalDominance_finThree hHermitian
    · linarith
    · linarith
    · linarith

@[simp]
theorem covarianceBoxEnclosure3_safe_iff (box : RationalCovarianceBox3) :
    covarianceBoxDecision3.Safe box ↔ CovarianceBoxSafe3 box := Iff.rfl

@[simp]
theorem covarianceBoxEnclosure3_contains_iff
    (box : RationalCovarianceBox3) (state : Covariance3) :
    covarianceBoxEnclosure3.Contains box state ↔
      SymmetricRealMatrixInBox state box := Iff.rfl

end Verification

end LeanPolar
