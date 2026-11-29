module

public import LeanPolar.Reconstruction.FullStokesErrorBounds
public import LeanPolar.Instrument.IdealFourAnalyzer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace LeanPolar

open Stokes

/-- The ideal six-state instrument distinguishes the two algebraic circular
states in its `R,L` channels. -/
example :
    IdealSixAnalyzer.measure rightCircular =
      ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), 1, 0] := by
  ext i
  fin_cases i <;>
    norm_num [IdealSixAnalyzer.measure, IdealSixAnalyzer.modulation,
      FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, rightCircular]

example :
    IdealSixAnalyzer.measure leftCircular =
      ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), 0, 1] := by
  ext i
  fin_cases i <;>
    norm_num [IdealSixAnalyzer.measure, IdealSixAnalyzer.modulation,
      FullStokesPolarimeter.measure, Stokes.fullCoordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, leftCircular]

/-- The old four-linear-analyzer model cannot distinguish opposite circular
states. -/
example : IdealFourAnalyzer.measure rightCircular =
    IdealFourAnalyzer.measure leftCircular := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, rightCircular, leftCircular]

/-- The new ideal inverse recovers circular polarization rather than setting
`S₃` to zero. -/
example : IdealFullStokes.reconstruct
    (IdealSixAnalyzer.measure rightCircular) = rightCircular :=
  IdealFullStokes.reconstruct_measure rightCircular

end LeanPolar
