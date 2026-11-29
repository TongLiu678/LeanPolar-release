module

public import LeanPolar.Jones.InducedMueller
public import LeanPolar.Mueller.Covariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Covariance of Jones-induced Mueller matrices

This module proves, under LeanPolar's fixed Stokes and covariance conventions,
that the covariance matrix of every deterministic Jones-induced Mueller matrix
is the scaled outer product of a single Jones vectorization.  The order is
**row-major**: `[J00, J01, J10, J11]`.

The resulting admissibility theorem is deliberately limited to the repository's
`MuellerMatrix.CovarianceAdmissible` predicate.  It does not assert passivity,
reciprocity, a gain bound, laboratory realizability, or complete Mueller
physicality.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesMat

/-- Column matrix containing the row-major vectorization
`[J00, J01, J10, J11]` of a Jones matrix.

This order agrees with `muellerToCoherency`'s row-major tensor coordinates;
in particular, `J01` is coordinate `1` and `J10` is coordinate `2`. -/
noncomputable def rowMajorVectorized (J : JonesMat) : Matrix (Fin 4) (Fin 1) ℂ :=
  fun i _ =>
    if i.val = 0 then J 0 0
    else if i.val = 1 then J 0 1
    else if i.val = 2 then J 1 0
    else J 1 1

@[simp]
theorem rowMajorVectorized_zero (J : JonesMat) :
    rowMajorVectorized J 0 0 = J 0 0 := by
  simp [rowMajorVectorized]

@[simp]
theorem rowMajorVectorized_one (J : JonesMat) :
    rowMajorVectorized J 1 0 = J 0 1 := by
  simp [rowMajorVectorized]

@[simp]
theorem rowMajorVectorized_two (J : JonesMat) :
    rowMajorVectorized J 2 0 = J 1 0 := by
  simp [rowMajorVectorized]

@[simp]
theorem rowMajorVectorized_three (J : JonesMat) :
    rowMajorVectorized J 3 0 = J 1 1 := by
  simp [rowMajorVectorized]

end JonesMat

/-- Entrywise expansion of the Jones-induced Mueller matrix in the fixed
Stokes coordinates. -/
theorem inducedMueller_apply (J : JonesMat) (i j : Fin 4) :
    inducedMueller J i j =
      Stokes.coordinates (JonesMat.actStokes J (stokesBasis j)) i := by
  simp [inducedMueller, actStokesCoordinatesLinear, stokesBasis]

set_option maxHeartbeats 4000000 in
/-- The covariance of every deterministic Jones-induced Mueller matrix is one
half of the row-major Jones vector outer product. -/
theorem muellerToCoherency_inducedMueller_eq_scaled_gram (J : JonesMat) :
    muellerToCoherency (inducedMueller J) =
      (1 / 2 : ℝ) •
        (JonesMat.rowMajorVectorized J *
          (JonesMat.rowMajorVectorized J).conjTranspose) := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    simp [muellerToCoherency, inducedMueller_apply,
      JonesMat.rowMajorVectorized, JonesMat.actStokes,
      JonesMat.actCoherency, stokesBasis, Stokes.toCoherency,
      Coherency.toStokes, Stokes.coordinates, Matrix.mul_apply,
      Matrix.conjTranspose, Fin.sum_univ_succ]
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;>
      ring

/-- Every deterministic Jones element lands in LeanPolar's narrow
covariance-admissibility cone. -/
theorem inducedMueller_covarianceAdmissible (J : JonesMat) :
    (inducedMueller J).CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    muellerToCoherency_inducedMueller_eq_scaled_gram]
  exact
    (Matrix.posSemidef_self_mul_conjTranspose
      (JonesMat.rowMajorVectorized J)).smul (by norm_num)

end LeanPolar
