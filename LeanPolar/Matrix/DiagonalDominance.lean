module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Positive semidefiniteness from symmetric diagonal dominance

This file records the dimension-generic exact-real theorem needed by the
Gram-plus-PSD-residual certificate.  It is a direct consequence of
Gershgorin's circle theorem and Mathlib's spectral characterization of
positive-semidefinite Hermitian matrices.
-/

@[expose] public section

namespace LeanPolar

namespace MatrixTheory

open WithLp

/-- A Hermitian real matrix whose diagonal entry in every row dominates the
sum of the norms of its off-diagonal entries is positive semidefinite. -/
theorem posSemidef_of_hermitian_row_diagonalDominance
    {n : Type} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hHermitian : A.IsHermitian)
    (hRows : ∀ i,
      ∑ j ∈ Finset.univ.erase i, ‖A i j‖ ≤ A i i) :
    A.PosSemidef := by
  rw [hHermitian.posSemidef_iff_eigenvalues_nonneg]
  intro eigenIndex
  change (0 : ℝ) ≤ hHermitian.eigenvalues eigenIndex
  have hEigenvector :
      Module.End.HasEigenvector (Matrix.toLin' A)
        (hHermitian.eigenvalues eigenIndex)
        (hHermitian.eigenvectorBasis eigenIndex) := by
    constructor
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hHermitian.mulVec_eigenvectorBasis eigenIndex
    · exact (ofLp_eq_zero 2).ne.2 <|
        hHermitian.eigenvectorBasis.orthonormal.ne_zero eigenIndex
  obtain ⟨row, hBall⟩ :=
    eigenvalue_mem_ball
      (Module.End.hasEigenvalue_of_hasEigenvector hEigenvector)
  rw [Metric.mem_closedBall, Real.dist_eq] at hBall
  have hDifference :
      A row row - hHermitian.eigenvalues eigenIndex ≤
        ∑ j ∈ Finset.univ.erase row, ‖A row j‖ :=
    (le_abs_self _).trans <| by simpa [abs_sub_comm] using hBall
  linarith [hRows row]

end MatrixTheory

end LeanPolar
