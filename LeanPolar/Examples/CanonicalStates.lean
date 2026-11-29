module

public import LeanPolar.Coherency
import Mathlib.Tactic.NormNum

/-!
# Canonical polarization states

These examples are convention-regression tests.  In particular, the two
circular matrices make an accidental future flip of the `S₃` sign visible.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

example : horizontal.toCoherency =
    !![(1 : ℂ), 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [horizontal, toCoherency]

example : vertical.toCoherency =
    !![(0 : ℂ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [vertical, toCoherency]

example : diagonal.toCoherency =
    !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [diagonal, toCoherency]

example : antiDiagonal.toCoherency =
    !![(1 / 2 : ℂ), -(1 / 2); -(1 / 2), 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [antiDiagonal, toCoherency]

example : rightCircular.toCoherency =
    !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [rightCircular, toCoherency]

example : leftCircular.toCoherency =
    !![(1 / 2 : ℂ), Complex.I / 2; -Complex.I / 2, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [leftCircular, toCoherency]

example : unpolarized.toCoherency =
    !![(1 / 2 : ℂ), 0; 0, 1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [unpolarized, toCoherency]

example : dark.toCoherency = 0 := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [dark, toCoherency]

example : horizontal.Physical := by
  norm_num [horizontal, Physical]

example : vertical.Physical := by
  norm_num [vertical, Physical]

example : diagonal.Physical := by
  norm_num [diagonal, Physical]

example : antiDiagonal.Physical := by
  norm_num [antiDiagonal, Physical]

example : rightCircular.Physical := by
  norm_num [rightCircular, Physical]

example : leftCircular.Physical := by
  norm_num [leftCircular, Physical]

example : unpolarized.Physical := by
  norm_num [unpolarized, Physical]

example : dark.Physical := by
  norm_num [dark, Physical]

example : horizontal.FullyPolarized := by
  norm_num [horizontal, FullyPolarized]

example : vertical.FullyPolarized := by
  norm_num [vertical, FullyPolarized]

example : diagonal.FullyPolarized := by
  norm_num [diagonal, FullyPolarized]

example : antiDiagonal.FullyPolarized := by
  norm_num [antiDiagonal, FullyPolarized]

example : rightCircular.FullyPolarized := by
  norm_num [rightCircular, FullyPolarized]

example : leftCircular.FullyPolarized := by
  norm_num [leftCircular, FullyPolarized]

example : ¬unpolarized.FullyPolarized := by
  norm_num [unpolarized, FullyPolarized]

example : ¬dark.FullyPolarized := by
  norm_num [dark, FullyPolarized]

end Stokes

end LeanPolar
