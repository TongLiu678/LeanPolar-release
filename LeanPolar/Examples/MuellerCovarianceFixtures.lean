module

public import LeanPolar.Mueller.Covariance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Convention-sensitive Mueller covariance fixtures

These examples pin the identity, a horizontal ideal polarizer and the
retarder with Jones coordinates `diag(1, i)`.  The last device maps LeanPolar's
`+45 degree` Stokes state to its algebraic `S3 = +1` circular state, making a
future `S3` sign flip observable.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace MuellerCovarianceFixtures

/-- Identity Mueller coordinates. -/
noncomputable def identity : MuellerMatrix :=
  fun i j => if i.val = j.val then 1 else 0

/-- Unit-axis ideal horizontal polarizer in the fixed Stokes order. -/
noncomputable def horizontalPolarizer : MuellerMatrix :=
  fun i j =>
    if (i.val = 0 ∨ i.val = 1) ∧ (j.val = 0 ∨ j.val = 1) then 1 / 2 else 0

/-- Retarder induced by Jones coordinates `diag(1, i)` under LeanPolar's
Pauli/Stokes convention. -/
noncomputable def quarterWavePlus : MuellerMatrix :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1
    else if i.val = 2 ∧ j.val = 3 then -1
    else if i.val = 3 ∧ j.val = 2 then 1
    else 0

/-- Column vectorization of the identity Jones matrix. -/
noncomputable def identityJonesVectorized : Matrix (Fin 4) (Fin 1) ℂ :=
  fun i _ => if i.val = 0 ∨ i.val = 3 then 1 else 0

/-- Column vectorization of the horizontal-polarizer Jones matrix. -/
noncomputable def horizontalPolarizerJonesVectorized : Matrix (Fin 4) (Fin 1) ℂ :=
  fun i _ => if i.val = 0 then 1 else 0

/-- Column vectorization of the `diag(1, i)` Jones retarder. -/
noncomputable def quarterWavePlusJonesVectorized : Matrix (Fin 4) (Fin 1) ℂ :=
  fun i _ => if i.val = 0 then 1 else if i.val = 3 then Complex.I else 0

example : muellerToCoherency identity =
    fun i j =>
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 3) ∨
          (i.val = 3 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 3) then 1 / 2 else 0 := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals norm_num [identity, muellerToCoherency]

example : muellerToCoherency horizontalPolarizer =
    fun i j => if i.val = 0 ∧ j.val = 0 then 1 / 2 else 0 := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals norm_num [horizontalPolarizer, muellerToCoherency]

/-- This off-diagonal sign is sensitive to the fixed `S3` convention. -/
example : muellerToCoherency quarterWavePlus =
    fun i j =>
      if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 3 ∧ j.val = 3) then 1 / 2
      else if i.val = 0 ∧ j.val = 3 then -Complex.I / 2
      else if i.val = 3 ∧ j.val = 0 then Complex.I / 2
      else 0 := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    norm_num [quarterWavePlus, muellerToCoherency] <;> ring

/-- The retarder fixture maps `S2 = +1` to `S3 = +1`; swapping the repository
circular convention would make this regression fail. -/
example : quarterWavePlus.act Stokes.diagonal = Stokes.rightCircular := by
  ext
  all_goals
    norm_num [MuellerMatrix.act, quarterWavePlus, Stokes.coordinates,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Stokes.diagonal,
      Stokes.rightCircular]

theorem identity_coherency_eq_scaled_gram :
    muellerToCoherency identity =
      (1 / 2 : ℝ) •
        (identityJonesVectorized * identityJonesVectorized.conjTranspose) := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    norm_num [identity, identityJonesVectorized, muellerToCoherency,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_unique,
      Fin.sum_univ_succ, Matrix.conjTranspose_apply, Complex.star_def]

theorem horizontalPolarizer_coherency_eq_scaled_gram :
    muellerToCoherency horizontalPolarizer =
      (1 / 2 : ℝ) •
        (horizontalPolarizerJonesVectorized *
          horizontalPolarizerJonesVectorized.conjTranspose) := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    norm_num [horizontalPolarizer, horizontalPolarizerJonesVectorized,
      muellerToCoherency, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fintype.sum_unique, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      Complex.star_def]

theorem quarterWavePlus_coherency_eq_scaled_gram :
    muellerToCoherency quarterWavePlus =
      (1 / 2 : ℝ) •
        (quarterWavePlusJonesVectorized *
          quarterWavePlusJonesVectorized.conjTranspose) := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    norm_num [quarterWavePlus, quarterWavePlusJonesVectorized,
      muellerToCoherency, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fintype.sum_unique, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
      Complex.star_def] <;> ring

example : identity.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible, identity_coherency_eq_scaled_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose identityJonesVectorized).smul
    (by norm_num)

example : horizontalPolarizer.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    horizontalPolarizer_coherency_eq_scaled_gram]
  exact
    (Matrix.posSemidef_self_mul_conjTranspose horizontalPolarizerJonesVectorized).smul
      (by norm_num)

example : quarterWavePlus.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    quarterWavePlus_coherency_eq_scaled_gram]
  exact
    (Matrix.posSemidef_self_mul_conjTranspose quarterWavePlusJonesVectorized).smul
      (by norm_num)

end MuellerCovarianceFixtures

end LeanPolar
