module

public import LeanPolar.Jones.InducedMueller
public import LeanPolar.Instrument.IdealSixAnalyzer
public import LeanPolar.Reconstruction.IdealFullStokes
public import LeanPolar.Reconstruction.FullStokesErrorBounds
public import LeanPolar.Stokes.Cone
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Jones analyzers

The matrices below are ideal projectors for the six repository Stokes states
`H,V,D,A,R,L`.  They provide the first executable bridge from the Jones layer
to the coefficient-level six-channel polarimeter.  Circular labels retain
LeanPolar's fixed algebraic convention (`R` has `S₃ = +1`).
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesMat

/-- Ideal horizontal linear analyzer. -/
def horizontalProjector : JonesMat := !![(1 : ℂ), 0; 0, 0]

/-- Ideal vertical linear analyzer. -/
def verticalProjector : JonesMat := !![0, 0; 0, (1 : ℂ)]

/-- Ideal `+45°` linear analyzer. -/
noncomputable def diagonalProjector : JonesMat :=
  !![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ);
      ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

/-- Ideal `-45°` linear analyzer. -/
noncomputable def antiDiagonalProjector : JonesMat :=
  !![((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ);
      -((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

/-- Ideal `S₃ = +1` circular analyzer in LeanPolar's convention. -/
noncomputable def rightCircularProjector : JonesMat :=
  !![((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ) * Complex.I;
      ((1 / 2 : ℝ) : ℂ) * Complex.I, ((1 / 2 : ℝ) : ℂ)]

/-- Ideal `S₃ = -1` circular analyzer in LeanPolar's convention. -/
noncomputable def leftCircularProjector : JonesMat :=
  !![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * Complex.I;
      -((1 / 2 : ℝ) : ℂ) * Complex.I, ((1 / 2 : ℝ) : ℂ)]

/-- Total intensity after an ideal Jones analyzer. -/
noncomputable def analyzerIntensity (J : JonesMat) (s : Stokes) : ℝ :=
  (actStokes J s).s0

/-! The Jones-side six-channel measurement is kept as a function on `Fin 6`,
so it can be compared directly with the coefficient-level polarimeter API. -/

noncomputable def sixAnalyzerJonesMeasure (s : Stokes) : IdealSixAnalyzer.Measurement :=
  ![
    analyzerIntensity horizontalProjector s,
    analyzerIntensity verticalProjector s,
    analyzerIntensity diagonalProjector s,
    analyzerIntensity antiDiagonalProjector s,
    analyzerIntensity rightCircularProjector s,
    analyzerIntensity leftCircularProjector s
  ]

theorem horizontalProjector_eq_toCoherency :
    horizontalProjector = Stokes.horizontal.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [horizontalProjector, Stokes.horizontal, Stokes.toCoherency]

theorem verticalProjector_eq_toCoherency :
    verticalProjector = Stokes.vertical.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [verticalProjector, Stokes.vertical, Stokes.toCoherency]

theorem diagonalProjector_eq_toCoherency :
    diagonalProjector = Stokes.diagonal.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [diagonalProjector, Stokes.diagonal, Stokes.toCoherency]

theorem antiDiagonalProjector_eq_toCoherency :
    antiDiagonalProjector = Stokes.antiDiagonal.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [antiDiagonalProjector, Stokes.antiDiagonal, Stokes.toCoherency]

theorem rightCircularProjector_eq_toCoherency :
    rightCircularProjector = Stokes.rightCircular.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [rightCircularProjector, Stokes.rightCircular, Stokes.toCoherency] <;>
      ring

theorem leftCircularProjector_eq_toCoherency :
    leftCircularProjector = Stokes.leftCircular.toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [leftCircularProjector, Stokes.leftCircular, Stokes.toCoherency] <;>
      ring

theorem horizontalProjector_posSemidef : horizontalProjector.PosSemidef := by
  rw [horizontalProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.horizontal, Stokes.Physical])

theorem verticalProjector_posSemidef : verticalProjector.PosSemidef := by
  rw [verticalProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.vertical, Stokes.Physical])

theorem diagonalProjector_posSemidef : diagonalProjector.PosSemidef := by
  rw [diagonalProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.diagonal, Stokes.Physical])

theorem antiDiagonalProjector_posSemidef : antiDiagonalProjector.PosSemidef := by
  rw [antiDiagonalProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.antiDiagonal, Stokes.Physical])

theorem rightCircularProjector_posSemidef : rightCircularProjector.PosSemidef := by
  rw [rightCircularProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.rightCircular, Stokes.Physical])

theorem leftCircularProjector_posSemidef : leftCircularProjector.PosSemidef := by
  rw [leftCircularProjector_eq_toCoherency]
  exact (Stokes.toCoherency_posSemidef_iff _).2 (by
    norm_num [Stokes.leftCircular, Stokes.Physical])

theorem horizontalProjector_isHermitian : horizontalProjector.IsHermitian :=
  horizontalProjector_posSemidef.isHermitian

theorem verticalProjector_isHermitian : verticalProjector.IsHermitian :=
  verticalProjector_posSemidef.isHermitian

theorem diagonalProjector_isHermitian : diagonalProjector.IsHermitian :=
  diagonalProjector_posSemidef.isHermitian

theorem antiDiagonalProjector_isHermitian : antiDiagonalProjector.IsHermitian :=
  antiDiagonalProjector_posSemidef.isHermitian

theorem rightCircularProjector_isHermitian : rightCircularProjector.IsHermitian :=
  rightCircularProjector_posSemidef.isHermitian

theorem leftCircularProjector_isHermitian : leftCircularProjector.IsHermitian :=
  leftCircularProjector_posSemidef.isHermitian

theorem analyzerIntensity_horizontal (s : Stokes) :
    analyzerIntensity horizontalProjector s = (s.s0 + s.s1) / 2 := by
  simp [analyzerIntensity, horizontalProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]

theorem analyzerIntensity_vertical (s : Stokes) :
    analyzerIntensity verticalProjector s = (s.s0 - s.s1) / 2 := by
  simp [analyzerIntensity, verticalProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]

theorem analyzerIntensity_diagonal (s : Stokes) :
    analyzerIntensity diagonalProjector s = (s.s0 + s.s2) / 2 := by
  simp [analyzerIntensity, diagonalProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]; ring

theorem analyzerIntensity_antiDiagonal (s : Stokes) :
    analyzerIntensity antiDiagonalProjector s = (s.s0 - s.s2) / 2 := by
  simp [analyzerIntensity, antiDiagonalProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]; ring

theorem analyzerIntensity_rightCircular (s : Stokes) :
    analyzerIntensity rightCircularProjector s = (s.s0 + s.s3) / 2 := by
  simp [analyzerIntensity, rightCircularProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]; ring

theorem analyzerIntensity_leftCircular (s : Stokes) :
    analyzerIntensity leftCircularProjector s = (s.s0 - s.s3) / 2 := by
  simp [analyzerIntensity, leftCircularProjector, actStokes, actCoherency,
    Stokes.toCoherency, Coherency.toStokes, Matrix.mul_apply,
    Matrix.conjTranspose, Fin.sum_univ_two]; ring

theorem sixAnalyzerJonesMeasure_eq_ideal (s : Stokes) :
    sixAnalyzerJonesMeasure s = IdealSixAnalyzer.measure s := by
  funext channel
  fin_cases channel <;>
    simp [sixAnalyzerJonesMeasure, IdealSixAnalyzer.measure,
      IdealSixAnalyzer.modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      analyzerIntensity_horizontal, analyzerIntensity_vertical,
      analyzerIntensity_diagonal, analyzerIntensity_antiDiagonal,
      analyzerIntensity_rightCircular, analyzerIntensity_leftCircular]
  <;> ring

theorem sixAnalyzerJonesMeasure_reconstruct (s : Stokes) :
    IdealFullStokes.reconstruct (sixAnalyzerJonesMeasure s) = s := by
  rw [sixAnalyzerJonesMeasure_eq_ideal]
  exact IdealFullStokes.reconstruct_measure s

theorem sixAnalyzerJonesMeasure_addNoise_l1_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : IdealFullStokes.ComponentwiseBoundedNoise ε noise) :
    IdealFullStokes.l1ReconstructionError
      (IdealFullStokes.reconstruct
        (IdealFullStokes.addNoise (sixAnalyzerJonesMeasure s) noise)) s ≤ 8 * ε := by
  rw [sixAnalyzerJonesMeasure_eq_ideal]
  exact IdealFullStokes.reconstruct_addNoise_l1_error s noise hNoise

end JonesMat

end LeanPolar
