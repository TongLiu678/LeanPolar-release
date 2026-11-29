module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A checked `3 x 3` symmetric diagonal-dominance PSD criterion

This file proves the exact-real theorem consumed by the covariance enclosure
checker.  The sufficient criterion is intentionally elementary and
conservative; it is not presented as a new PSD characterization.
-/

@[expose] public section

namespace LeanPolar

namespace MatrixTheory

/-- The two-coordinate quadratic block associated with one symmetric
off-diagonal matrix entry is nonnegative. -/
theorem abs_mul_sq_add_cross_add_abs_mul_sq_nonneg (a x y : ℝ) :
    0 ≤ |a| * x ^ 2 + 2 * a * x * y + |a| * y ^ 2 := by
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha]
    have hSquare : 0 ≤ a * (x + y) ^ 2 :=
      mul_nonneg ha (sq_nonneg (x + y))
    nlinarith
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [abs_of_nonpos ha']
    have hSquare : 0 ≤ (-a) * (x - y) ^ 2 :=
      mul_nonneg (neg_nonneg.mpr ha') (sq_nonneg (x - y))
    nlinarith

/-- A Hermitian real `3 x 3` matrix whose diagonal dominates the absolute
off-diagonal row sum is positive semidefinite. -/
theorem posSemidef_of_symmetric_diagonalDominance_finThree
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hHermitian : A.IsHermitian)
    (hRow0 : |A 0 1| + |A 0 2| ≤ A 0 0)
    (hRow1 : |A 1 0| + |A 1 2| ≤ A 1 1)
    (hRow2 : |A 2 0| + |A 2 1| ≤ A 2 2) :
    A.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hHermitian fun x => ?_
  have h10 : A 1 0 = A 0 1 := by
    simpa using hHermitian.apply 0 1
  have h20 : A 2 0 = A 0 2 := by
    simpa using hHermitian.apply 0 2
  have h21 : A 2 1 = A 1 2 := by
    simpa using hHermitian.apply 1 2
  have hResidual0 :
      0 ≤ (A 0 0 - |A 0 1| - |A 0 2|) * (x 0) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg (x 0))
  have hResidual1 :
      0 ≤ (A 1 1 - |A 0 1| - |A 1 2|) * (x 1) ^ 2 := by
    apply mul_nonneg
    · rw [← h10]
      linarith
    · exact sq_nonneg (x 1)
  have hResidual2 :
      0 ≤ (A 2 2 - |A 0 2| - |A 1 2|) * (x 2) ^ 2 := by
    apply mul_nonneg
    · rw [← h20, ← h21]
      linarith
    · exact sq_nonneg (x 2)
  have hCross01 :=
    abs_mul_sq_add_cross_add_abs_mul_sq_nonneg (A 0 1) (x 0) (x 1)
  have hCross02 :=
    abs_mul_sq_add_cross_add_abs_mul_sq_nonneg (A 0 2) (x 0) (x 2)
  have hCross12 :=
    abs_mul_sq_add_cross_add_abs_mul_sq_nonneg (A 1 2) (x 1) (x 2)
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  rw [h10, h20, h21]
  nlinarith

end MatrixTheory

end LeanPolar
