module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Gram matrices with nonnegative diagonal residuals

This file records the dimension-generic exact-real PSD composition theorem
used by the Gram-diagonal certificate checker.  The result is standard matrix
algebra; the project contribution is the checked certificate path built on top
of it, not the Gram parameterization itself.
-/

@[expose] public section

namespace LeanPolar

namespace MatrixTheory

/-- A real Gram matrix plus a nonnegative diagonal matrix is positive
semidefinite in every finite dimension. -/
theorem posSemidef_gram_add_nonnegative_diagonal
    {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (factor : Matrix n k ℝ) (diagonalResidual : n → ℝ)
    (hResidual : ∀ i, 0 ≤ diagonalResidual i) :
    (factor * factor.conjTranspose +
      Matrix.diagonal diagonalResidual).PosSemidef := by
  exact (Matrix.posSemidef_self_mul_conjTranspose factor).add
    (Matrix.PosSemidef.diagonal hResidual)

end MatrixTheory

end LeanPolar
