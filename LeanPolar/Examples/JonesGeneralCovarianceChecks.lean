module

public import LeanPolar.Jones.MuellerCovariance
public import LeanPolar.Jones.StandardDevices
public import LeanPolar.Examples.MuellerCovarianceFixtures
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# General Jones-to-Mueller covariance regression checks

These checks pin the row-major coordinate order and show that the general
scaled-Gram theorem specializes to the three earlier convention fixtures.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesGeneralCovarianceChecks

open MuellerCovarianceFixtures

/-- Every Jones-induced Mueller matrix has the convention-fixed scaled Gram
covariance, uniformly in the Jones matrix. -/
theorem general_scaled_gram (J : JonesMat) :
    muellerToCoherency (inducedMueller J) =
      (1 / 2 : ℝ) •
        (JonesMat.rowMajorVectorized J *
          (JonesMat.rowMajorVectorized J).conjTranspose) :=
  muellerToCoherency_inducedMueller_eq_scaled_gram J

/-- The general bridge implies covariance admissibility for every Jones
matrix, without a nonzero or invertibility hypothesis. -/
theorem general_covariance_admissible (J : JonesMat) :
    (inducedMueller J).CovarianceAdmissible :=
  inducedMueller_covarianceAdmissible J

noncomputable def upperRightUnitJones : JonesMat :=
  !![(0 : ℂ), 1; 0, 0]

noncomputable def lowerLeftUnitJones : JonesMat :=
  !![(0 : ℂ), 0; 1, 0]

/-- `J01` occupies row-major coordinate `1`, not coordinate `2`. -/
theorem upperRight_coordinate_one :
    JonesMat.rowMajorVectorized upperRightUnitJones 1 0 = 1 := by
  norm_num [JonesMat.rowMajorVectorized, upperRightUnitJones]

theorem upperRight_coordinate_two :
    JonesMat.rowMajorVectorized upperRightUnitJones 2 0 = 0 := by
  norm_num [JonesMat.rowMajorVectorized, upperRightUnitJones]

/-- `J10` occupies row-major coordinate `2`, not coordinate `1`. -/
theorem lowerLeft_coordinate_two :
    JonesMat.rowMajorVectorized lowerLeftUnitJones 2 0 = 1 := by
  norm_num [JonesMat.rowMajorVectorized, lowerLeftUnitJones]

theorem lowerLeft_coordinate_one :
    JonesMat.rowMajorVectorized lowerLeftUnitJones 1 0 = 0 := by
  norm_num [JonesMat.rowMajorVectorized, lowerLeftUnitJones]

/-- The general vectorization agrees with the historical identity fixture. -/
theorem identity_vectorization :
    JonesMat.rowMajorVectorized (1 : JonesMat) = identityJonesVectorized := by
  ext i j
  fin_cases i
  all_goals norm_num [JonesMat.rowMajorVectorized, identityJonesVectorized,
    Matrix.one_apply]

/-- The general vectorization agrees with the historical horizontal-polarizer
fixture. -/
theorem horizontalProjector_vectorization :
    JonesMat.rowMajorVectorized JonesMat.horizontalProjector =
      horizontalPolarizerJonesVectorized := by
  ext i j
  fin_cases i
  all_goals norm_num [JonesMat.rowMajorVectorized,
    JonesMat.horizontalProjector, horizontalPolarizerJonesVectorized]

/-- The general vectorization agrees with the historical `diag(1,i)` retarder
fixture, including its circular-polarization sign canary. -/
theorem quarterWavePlus_vectorization :
    JonesMat.rowMajorVectorized (!![(1 : ℂ), 0; 0, Complex.I]) =
      quarterWavePlusJonesVectorized := by
  ext i j
  fin_cases i
  all_goals norm_num [JonesMat.rowMajorVectorized,
    quarterWavePlusJonesVectorized]

end JonesGeneralCovarianceChecks

end LeanPolar
