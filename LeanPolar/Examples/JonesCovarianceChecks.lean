module

public import LeanPolar.Jones.StandardDevices
public import LeanPolar.Examples.MuellerCovarianceFixtures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Jones-induced Mueller / covariance bridge

These named checks connect the deterministic Jones action to the existing
Mueller covariance-admissibility fixtures.  The statements are deliberately
about the repository's narrow `CovarianceAdmissible` predicate; they do not
claim general Mueller realizability, passivity, reciprocity, or laboratory
calibration validity.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Examples

open MuellerCovarianceFixtures

theorem inducedMueller_one_eq_identity :
    inducedMueller (1 : JonesMat) = identity := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act, JonesMat.actStokes_one]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    simp [MuellerMatrix.act, identity, Stokes.coordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]

theorem inducedMueller_horizontalProjector_eq_fixture :
    inducedMueller JonesMat.horizontalProjector = horizontalPolarizer := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [JonesMat.horizontalProjector, JonesMat.actStokes,
      JonesMat.actCoherency, MuellerMatrix.act, horizontalPolarizer,
      Stokes.toCoherency, Coherency.toStokes, Stokes.coordinates,
      Matrix.mul_apply, Matrix.conjTranspose, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_succ] <;> ring

theorem inducedMueller_quarterWavePlus_eq_fixture :
    inducedMueller (!![(1 : ℂ), 0; 0, Complex.I]) = quarterWavePlus := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [JonesMat.actStokes, JonesMat.actCoherency, MuellerMatrix.act,
      quarterWavePlus, Stokes.toCoherency, Coherency.toStokes,
      Stokes.coordinates, Matrix.mul_apply, Matrix.conjTranspose,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ];
    ring

theorem identity_covariance_admissible :
    identity.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    identity_coherency_eq_scaled_gram]
  exact (Matrix.posSemidef_self_mul_conjTranspose identityJonesVectorized).smul
    (by norm_num)

theorem horizontalPolarizer_covariance_admissible :
    horizontalPolarizer.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    horizontalPolarizer_coherency_eq_scaled_gram]
  exact
    (Matrix.posSemidef_self_mul_conjTranspose
      horizontalPolarizerJonesVectorized).smul (by norm_num)

theorem quarterWavePlus_covariance_admissible :
    quarterWavePlus.CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    quarterWavePlus_coherency_eq_scaled_gram]
  exact
    (Matrix.posSemidef_self_mul_conjTranspose
      quarterWavePlusJonesVectorized).smul (by norm_num)

theorem inducedMueller_one_covariance_admissible :
    (inducedMueller (1 : JonesMat)).CovarianceAdmissible := by
  rw [inducedMueller_one_eq_identity]
  exact identity_covariance_admissible

theorem inducedMueller_horizontalProjector_covariance_admissible :
    (inducedMueller JonesMat.horizontalProjector).CovarianceAdmissible := by
  rw [inducedMueller_horizontalProjector_eq_fixture]
  exact horizontalPolarizer_covariance_admissible

theorem inducedMueller_quarterWavePlus_covariance_admissible :
    (inducedMueller (!![(1 : ℂ), 0; 0, Complex.I])).CovarianceAdmissible := by
  rw [inducedMueller_quarterWavePlus_eq_fixture]
  exact quarterWavePlus_covariance_admissible

end Examples

end LeanPolar
