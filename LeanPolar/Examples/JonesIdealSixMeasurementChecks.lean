module

public import LeanPolar.Jones.IdealSixMeasurement
import Mathlib.Tactic.NormNum

/-!
# Regression checks for direct pure-Jones ideal six-state measurement

These are exact algebraic checks of the Jones/coherency/Stokes/ideal-analyzer
commuting path. They are not instrument calibration or experimental tests.
-/

@[expose] public section

namespace LeanPolar
namespace JonesIdealSixMeasurementChecks

noncomputable section

/-- A horizontal Jones amplitude is recovered as horizontal Stokes data. -/
example :
    IdealFullStokes.reconstruct
        (JonesVec.idealSixAnalyzerMeasure JonesVec.horizontal) =
      Stokes.horizontal := by
  rw [JonesVec.idealSixAnalyzerMeasure_reconstruct]
  norm_num [JonesVec.horizontal, JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes, Matrix.vecMulVec_apply]
  rfl

/-- The opposite intensity-two algebraic circular Jones states remain distinguishable through
the direct six-state measurement chain. -/
example :
    IdealFullStokes.reconstruct
        (JonesVec.idealSixAnalyzerMeasure ![(1 : Complex), -Complex.I]) =
      { s0 := 2, s1 := 0, s2 := 0, s3 := -2 } := by
  rw [JonesVec.idealSixAnalyzerMeasure_reconstruct]
  norm_num [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
    Matrix.vecMulVec_apply]

example :
    IdealFullStokes.reconstruct
        (JonesVec.idealSixAnalyzerMeasure ![(1 : Complex), Complex.I]) =
      { s0 := 2, s1 := 0, s2 := 0, s3 := 2 } := by
  rw [JonesVec.idealSixAnalyzerMeasure_reconstruct]
  norm_num [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
    Matrix.vecMulVec_apply]

/-- An ideal quarter-wave plate before the analyzer chain is read through its
induced Mueller action, not by an extra convention-specific rule. -/
example (psi : JonesVec) :
    IdealFullStokes.reconstruct
        (JonesVec.idealSixAnalyzerMeasure
          (Matrix.mulVec !![1, 0; 0, Complex.I] psi)) =
      (inducedMueller !![1, 0; 0, Complex.I]).act (JonesVec.toStokes psi) := by
  exact JonesVec.idealSixAnalyzerMeasure_after_device
    !![1, 0; 0, Complex.I] psi

end
