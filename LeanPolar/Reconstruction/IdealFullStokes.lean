module

public import LeanPolar.Instrument.IdealSixAnalyzer
import Mathlib.Tactic.Ring

/-!
# Exact reconstruction for the ideal six-state full-Stokes model

The inverse uses three complementary analyzer pairs:
`S₀ = H + V`, `S₁ = H - V`, `S₂ = D - A`, and `S₃ = R - L`.
-/

@[expose] public section

namespace LeanPolar

namespace IdealFullStokes

/-- Exact closed-form inverse in channel order `H,V,D,A,R,L`. -/
def reconstruct (y : IdealSixAnalyzer.Measurement) : Stokes where
  s0 := y 0 + y 1
  s1 := y 0 - y 1
  s2 := y 2 - y 3
  s3 := y 4 - y 5

/-- The ideal six-state system recovers all four Stokes coordinates exactly. -/
theorem reconstruct_measure (s : Stokes) :
    reconstruct (IdealSixAnalyzer.measure s) = s := by
  ext <;>
    simp [reconstruct, IdealSixAnalyzer.measure, IdealSixAnalyzer.modulation,
      FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ] <;>
    ring

/-- The ideal six-state measurement is injective on all four Stokes
coordinates, including `S₃`. -/
theorem measure_injective : Function.Injective IdealSixAnalyzer.measure := by
  intro first second hMeasurement
  rw [← reconstruct_measure first, ← reconstruct_measure second, hMeasurement]

end IdealFullStokes

end LeanPolar
