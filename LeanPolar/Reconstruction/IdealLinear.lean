module

public import LeanPolar.Instrument.IdealFourAnalyzer
import Mathlib.Tactic.Ring

/-!
# Closed-form reconstruction for the ideal four-analyzer model

The inverse below exposes every scale factor through the channel equations:
`S₀ = y₀ + y₂`, `S₁ = y₀ - y₂`, `S₂ = y₁ - y₃`, and `S₃ = 0`.
The ideal linear polarimeter does not observe circular polarization.
-/

@[expose] public section

namespace LeanPolar

namespace IdealLinear

/-- Exact closed-form inverse in channel order `0°, 45°, 90°, 135°`. -/
def reconstruct (y : LinearMeasurement) : Stokes where
  s0 := y 0 + y 2
  s1 := y 0 - y 2
  s2 := y 1 - y 3
  s3 := 0

/-- Measuring and reconstructing recovers exactly the three observable Stokes
coordinates and sets the unobserved circular coordinate to zero. -/
theorem reconstruct_measure (s : Stokes) :
    reconstruct (IdealFourAnalyzer.measure s) =
      { s0 := s.s0, s1 := s.s1, s2 := s.s2, s3 := 0 } := by
  ext <;>
    simp [reconstruct, IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;>
    ring

/-- The ideal closed-form inverse is an exact left inverse on the linear-Stokes
subspace. -/
theorem reconstruct_measure_linear (s : Stokes) (hLinear : s.Linear) :
    reconstruct (IdealFourAnalyzer.measure s) = s := by
  rw [reconstruct_measure]
  ext <;> simp_all [Stokes.Linear]

end IdealLinear

end LeanPolar
