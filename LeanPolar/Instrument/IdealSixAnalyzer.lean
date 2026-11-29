module

public import LeanPolar.Instrument.FullStokes
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Ideal six-state full-Stokes polarimeter

The channel order is exactly `H,V,D,A,R,L`.  The analyzer rows are
`1/2 [1,±1,0,0]`, `1/2 [1,0,±1,0]`, and `1/2 [1,0,0,±1]` under LeanPolar's
fixed algebraic `S₃` convention.  `R` and `L` here name the repository states;
laboratory handedness additionally requires propagation, viewing, and
time-harmonic conventions.
-/

@[expose] public section

namespace LeanPolar

namespace IdealSixAnalyzer

/-- Six analyzer channels in order `H,V,D,A,R,L`. -/
abbrev Measurement := FullStokesMeasurement (Fin 6)

/-- Exact six-state full-Stokes modulation coefficients. -/
noncomputable def modulation : FullStokesModulation (Fin 6) :=
  !![
    (1 / 2 : ℝ),  (1 / 2 : ℝ),  0,              0;
    (1 / 2 : ℝ), -(1 / 2 : ℝ),  0,              0;
    (1 / 2 : ℝ),  0,              (1 / 2 : ℝ),  0;
    (1 / 2 : ℝ),  0,             -(1 / 2 : ℝ),  0;
    (1 / 2 : ℝ),  0,              0,              (1 / 2 : ℝ);
    (1 / 2 : ℝ),  0,              0,             -(1 / 2 : ℝ)
  ]

/-- Measure all four Stokes coordinates with the ideal six-state analyzer. -/
noncomputable def measure (s : Stokes) : Measurement :=
  FullStokesPolarimeter.measure modulation s

/-- Every ideal `H,V,D,A,R,L` analyzer intensity is nonnegative for every
physical Stokes vector. -/
theorem measure_nonnegative {s : Stokes} (hPhysical : s.Physical)
    (channel : Fin 6) : 0 ≤ measure s channel := by
  rcases hPhysical with ⟨hs0, hcone⟩
  fin_cases channel <;>
    simp [measure, modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    nlinarith [sq_nonneg s.s1, sq_nonneg s.s2, sq_nonneg s.s3,
      sq_nonneg (s.s0 + s.s1), sq_nonneg (s.s0 - s.s1),
      sq_nonneg (s.s0 + s.s2), sq_nonneg (s.s0 - s.s2),
      sq_nonneg (s.s0 + s.s3), sq_nonneg (s.s0 - s.s3)]

end IdealSixAnalyzer

end LeanPolar
