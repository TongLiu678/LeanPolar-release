module

public import LeanPolar.Jones.StandardDevices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Regression checks for the Jones analyzer bridge

These checks make the fixed H/V/D/A/R/L convention executable.  In particular,
the last theorem records that the circular analyzer pair recovers the signed
`S₃` coordinate used by LeanPolar.
-/

@[expose] public section

namespace LeanPolar

namespace JonesActionChecks

theorem horizontal_on_horizontal :
    JonesMat.analyzerIntensity JonesMat.horizontalProjector Stokes.horizontal = 1 := by
  rw [JonesMat.analyzerIntensity_horizontal]
  norm_num [Stokes.horizontal]

theorem vertical_on_vertical :
    JonesMat.analyzerIntensity JonesMat.verticalProjector Stokes.vertical = 1 := by
  rw [JonesMat.analyzerIntensity_vertical]
  norm_num [Stokes.vertical]

theorem diagonal_on_diagonal :
    JonesMat.analyzerIntensity JonesMat.diagonalProjector Stokes.diagonal = 1 := by
  rw [JonesMat.analyzerIntensity_diagonal]
  norm_num [Stokes.diagonal]

theorem antiDiagonal_on_antiDiagonal :
    JonesMat.analyzerIntensity JonesMat.antiDiagonalProjector Stokes.antiDiagonal = 1 := by
  rw [JonesMat.analyzerIntensity_antiDiagonal]
  norm_num [Stokes.antiDiagonal]

theorem rightCircular_on_rightCircular :
    JonesMat.analyzerIntensity JonesMat.rightCircularProjector Stokes.rightCircular = 1 := by
  rw [JonesMat.analyzerIntensity_rightCircular]
  norm_num [Stokes.rightCircular]

theorem leftCircular_on_leftCircular :
    JonesMat.analyzerIntensity JonesMat.leftCircularProjector Stokes.leftCircular = 1 := by
  rw [JonesMat.analyzerIntensity_leftCircular]
  norm_num [Stokes.leftCircular]

theorem circular_pair_recovers_s3 (s : Stokes) :
    JonesMat.analyzerIntensity JonesMat.rightCircularProjector s -
        JonesMat.analyzerIntensity JonesMat.leftCircularProjector s = s.s3 := by
  rw [JonesMat.analyzerIntensity_rightCircular,
    JonesMat.analyzerIntensity_leftCircular]
  ring

theorem jones_measure_reconstructs (s : Stokes) :
    IdealFullStokes.reconstruct (JonesMat.sixAnalyzerJonesMeasure s) = s :=
  JonesMat.sixAnalyzerJonesMeasure_reconstruct s

/-! A concrete regression for the abstract global-phase laws. -/

theorem imaginary_global_phase_coherency_invariant (J : JonesMat) (C : Coherency) :
    JonesMat.actCoherency (Complex.I • J) C = JonesMat.actCoherency J C := by
  apply JonesMat.actCoherency_globalPhase
  norm_num

theorem imaginary_global_phase_stokes_invariant (J : JonesMat) (s : Stokes) :
    JonesMat.actStokes (Complex.I • J) s = JonesMat.actStokes J s := by
  apply JonesMat.actStokes_globalPhase
  norm_num

theorem imaginary_global_phase_mueller_invariant (J : JonesMat) :
    inducedMueller (Complex.I • J) = inducedMueller J := by
  apply inducedMueller_globalPhase
  norm_num

end JonesActionChecks

end LeanPolar
