module

public import LeanPolar.Jones.ParameterizedDevices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameterized Jones chains for the ideal full-Stokes analyzer

The coefficient-level six-channel theorem already exists for the ideal
projectors.  This file makes the physical chain explicit: four linear
polarizers are parameterized by their axis angles, while the two circular
channels are a quarter-wave plate followed by a +45-degree polarizer.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesMat

noncomputable def horizontalChain : JonesMat := linearProjector 0
noncomputable def verticalChain : JonesMat := linearProjector (Real.pi / 2)
noncomputable def diagonalChain : JonesMat := linearProjector (Real.pi / 4)
noncomputable def antiDiagonalChain : JonesMat := linearProjector (-(Real.pi / 4))

theorem horizontalChain_eq_projector :
    horizontalChain = horizontalProjector := by
  rw [horizontalChain, linearProjector_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      norm_num [horizontalProjector]

theorem verticalChain_eq_projector :
    verticalChain = verticalProjector := by
  rw [verticalChain, linearProjector_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      norm_num [verticalProjector, Real.sin_pi_div_two, Real.cos_pi_div_two]

theorem diagonalChain_eq_projector :
    diagonalChain = diagonalProjector := by
  have hs : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [diagonalChain, linearProjector_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [diagonalProjector, Real.sin_pi_div_four,
        Real.cos_pi_div_four, Complex.mul_re, Complex.mul_im, pow_two] <;>
      nlinarith [hs]

theorem antiDiagonalChain_eq_projector :
    antiDiagonalChain = antiDiagonalProjector := by
  have hs : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [antiDiagonalChain, linearProjector_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [antiDiagonalProjector, Real.sin_neg, Real.cos_neg,
        Real.sin_pi_div_four, Real.cos_pi_div_four,
        Complex.mul_re, Complex.mul_im, pow_two] <;>
      nlinarith [hs]

noncomputable def parameterizedSixAnalyzerMeasure (s : Stokes) :
    IdealSixAnalyzer.Measurement := ![
      analyzerIntensity horizontalChain s,
      analyzerIntensity verticalChain s,
      analyzerIntensity diagonalChain s,
      analyzerIntensity antiDiagonalChain s,
      analyzerIntensity rightCircularAnalyzerChain s,
      analyzerIntensity leftCircularAnalyzerChain s
    ]

theorem parameterizedSixAnalyzerMeasure_eq_projector_measure (s : Stokes) :
    parameterizedSixAnalyzerMeasure s = sixAnalyzerJonesMeasure s := by
  funext channel
  fin_cases channel
  · change analyzerIntensity horizontalChain s =
      analyzerIntensity horizontalProjector s
    rw [horizontalChain_eq_projector]
  · change analyzerIntensity verticalChain s =
      analyzerIntensity verticalProjector s
    rw [verticalChain_eq_projector]
  · change analyzerIntensity diagonalChain s =
      analyzerIntensity diagonalProjector s
    rw [diagonalChain_eq_projector]
  · change analyzerIntensity antiDiagonalChain s =
      analyzerIntensity antiDiagonalProjector s
    rw [antiDiagonalChain_eq_projector]
  · change analyzerIntensity rightCircularAnalyzerChain s =
      analyzerIntensity rightCircularProjector s
    exact rightCircularAnalyzerChain_measurement_eq s
  · change analyzerIntensity leftCircularAnalyzerChain s =
      analyzerIntensity leftCircularProjector s
    exact leftCircularAnalyzerChain_measurement_eq s

theorem parameterizedSixAnalyzerMeasure_reconstruct (s : Stokes) :
    IdealFullStokes.reconstruct (parameterizedSixAnalyzerMeasure s) = s := by
  rw [parameterizedSixAnalyzerMeasure_eq_projector_measure]
  exact sixAnalyzerJonesMeasure_reconstruct s

theorem parameterizedSixAnalyzerMeasure_eq_ideal (s : Stokes) :
    parameterizedSixAnalyzerMeasure s = IdealSixAnalyzer.measure s := by
  rw [parameterizedSixAnalyzerMeasure_eq_projector_measure]
  exact sixAnalyzerJonesMeasure_eq_ideal s

end JonesMat

end LeanPolar
