module

public import LeanPolar.Instrument.IdealFourAnalyzer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace LeanPolar

open Stokes

/-- A horizontal unit Stokes state produces the ideal `0°, 45°, 90°, 135°`
analyzer intensities `(1, 1/2, 0, 1/2)`. -/
example :
    IdealFourAnalyzer.measure horizontal =
      ![(1 : ℝ), (1 / 2 : ℝ), (0 : ℝ), (1 / 2 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, horizontal]

example :
    IdealFourAnalyzer.measure vertical =
      ![(0 : ℝ), (1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, vertical]

example :
    IdealFourAnalyzer.measure diagonal =
      ![(1 / 2 : ℝ), (1 : ℝ), (1 / 2 : ℝ), (0 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, diagonal]

example :
    IdealFourAnalyzer.measure antiDiagonal =
      ![(1 / 2 : ℝ), (0 : ℝ), (1 / 2 : ℝ), (1 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, antiDiagonal]

example :
    IdealFourAnalyzer.measure unpolarized =
      ![(1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, unpolarized]

example :
    IdealFourAnalyzer.measure dark =
      ![(0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)] := by
  ext i
  fin_cases i <;>
    norm_num [IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
      LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, dark]

/-- Every channel of the ideal analyzer is nonnegative on a physical linear
Stokes state.  Both physical assumptions and the channel are explicit. -/
example {s : Stokes} (hPhysical : s.Physical) (hLinear : s.Linear) (channel : Fin 4) :
    0 ≤ IdealFourAnalyzer.measure s channel :=
  IdealFourAnalyzer.measure_nonnegative hPhysical hLinear channel

end LeanPolar
