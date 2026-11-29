module

public import LeanPolar.Instrument.LinearStokes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ideal four-analyzer linear polarimeter

The channel order is exactly `0°, 45°, 90°, 135°`.  Each row includes the
physical analyzer factor `1/2`, so the rows are respectively
`1/2 [1, 1, 0]`, `1/2 [1, 0, 1]`, `1/2 [1, -1, 0]`, and
`1/2 [1, 0, -1]`.  This is a coefficient-level exact-real model; it contains no
trigonometric calibration layer.
-/

@[expose] public section

namespace LeanPolar

namespace IdealFourAnalyzer

/-- Exact modulation coefficients in channel order `0°, 45°, 90°, 135°`. -/
noncomputable def modulation : LinearModulation :=
  !![
    (1 / 2 : ℝ),  (1 / 2 : ℝ),  0;
    (1 / 2 : ℝ),  0,              (1 / 2 : ℝ);
    (1 / 2 : ℝ), -(1 / 2 : ℝ),  0;
    (1 / 2 : ℝ),  0,             -(1 / 2 : ℝ)
  ]

/-- Measure a Stokes vector with the ideal four-analyzer modulation matrix. -/
noncomputable def measure (s : Stokes) : LinearMeasurement :=
  LinearPolarimeter.measure modulation s

/-- Changing only `S₃` leaves every linear-analyzer channel unchanged. -/
theorem measure_set_s3 (s : Stokes) (value : ℝ) :
    measure { s with s3 := value } = measure s := by
  rfl

/-- Four linear analyzer channels are not injective on full Stokes space:
opposite algebraic circular states have identical measurements. -/
theorem measure_not_injective : ¬ Function.Injective measure := by
  intro hInjective
  have hStates : Stokes.rightCircular = Stokes.leftCircular :=
    hInjective (by
      ext channel
      fin_cases channel <;>
        norm_num [measure, modulation, LinearPolarimeter.measure,
          Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Stokes.rightCircular, Stokes.leftCircular])
  have hS3 := congrArg Stokes.s3 hStates
  norm_num [Stokes.rightCircular, Stokes.leftCircular] at hS3

/-- Every `0°`, `45°`, `90°`, or `135°` analyzer intensity is nonnegative for
a physical Stokes vector in the linear-polarization subspace.  The hypotheses
and selected channel are explicit in the statement. -/
theorem measure_nonnegative {s : Stokes} (hPhysical : s.Physical)
    (hLinear : s.Linear) (channel : Fin 4) :
    0 ≤ measure s channel := by
  rcases hPhysical with ⟨hs0, hcone⟩
  rw [Stokes.Linear] at hLinear
  rw [hLinear] at hcone
  fin_cases channel <;>
    simp [measure, modulation, LinearPolarimeter.measure, Stokes.linearCoordinates,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    nlinarith [sq_nonneg s.s1, sq_nonneg s.s2,
      sq_nonneg (s.s0 + s.s1), sq_nonneg (s.s0 - s.s1),
      sq_nonneg (s.s0 + s.s2), sq_nonneg (s.s0 - s.s2)]

end IdealFourAnalyzer

end LeanPolar
