module

public import LeanPolar.Jones.State
public import LeanPolar.Jones.StandardDevices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pure Jones-state regression checks

These checks pin the pure-state outer-product convention and the order of
noncommuting Jones devices.  The circular fixtures are intentionally left at
intensity two, avoiding square-root normalization while still fixing the sign
of `S₃` exactly.
-/

@[expose] public section

namespace LeanPolar

namespace JonesStateChecks

theorem horizontal_coherency_exact :
    JonesVec.toCoherency ![(1 : ℂ), 0] = !![(1 : ℂ), 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [JonesVec.toCoherency]

theorem horizontal_stokes_exact :
    JonesVec.toStokes ![(1 : ℂ), 0] = Stokes.horizontal := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes, Stokes.horizontal]

theorem vertical_stokes_exact :
    JonesVec.toStokes ![(0 : ℂ), 1] = Stokes.vertical := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes, Stokes.vertical]

theorem diagonal_raw_stokes_exact :
    JonesVec.toStokes ![(1 : ℂ), 1] = ⟨2, 0, 2, 0⟩ := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes]

theorem antiDiagonal_raw_stokes_exact :
    JonesVec.toStokes ![(1 : ℂ), -1] = ⟨2, 0, -2, 0⟩ := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes]

theorem rightCircular_raw_stokes_exact :
    JonesVec.toStokes ![(1 : ℂ), Complex.I] = ⟨2, 0, 0, 2⟩ := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes]

theorem leftCircular_raw_stokes_exact :
    JonesVec.toStokes ![(1 : ℂ), -Complex.I] = ⟨2, 0, 0, -2⟩ := by
  ext <;> norm_num [JonesVec.toStokes, JonesVec.toCoherency,
    Coherency.toStokes]

theorem pure_state_propagation_commutes (J : JonesMat) (ψ : JonesVec) :
    JonesVec.toCoherency (Matrix.mulVec J ψ) =
      JonesMat.actCoherency J (JonesVec.toCoherency ψ) :=
  JonesVec.toCoherency_mulVec J ψ

theorem pure_state_stokes_propagation_commutes (J : JonesMat) (ψ : JonesVec) :
    JonesVec.toStokes (Matrix.mulVec J ψ) =
      JonesMat.actStokes J (JonesVec.toStokes ψ) :=
  JonesVec.toStokes_mulVec J ψ

/-- Passing a vertical field first through the diagonal analyzer and then the
horizontal analyzer leaves a nonzero horizontal field. -/
theorem horizontal_after_diagonal_on_vertical :
    Matrix.mulVec (JonesMat.horizontalProjector * JonesMat.diagonalProjector)
        ![(0 : ℂ), 1] = ![((1 / 2 : ℝ) : ℂ), 0] := by
  funext i
  fin_cases i
  all_goals
    norm_num [JonesMat.horizontalProjector, JonesMat.diagonalProjector,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Reversing the two analyzers kills the same vertical input, pinning the
right-to-left device convention for matrix products. -/
theorem diagonal_after_horizontal_on_vertical :
    Matrix.mulVec (JonesMat.diagonalProjector * JonesMat.horizontalProjector)
        ![(0 : ℂ), 1] = 0 := by
  funext i
  fin_cases i
  all_goals
    norm_num [JonesMat.horizontalProjector, JonesMat.diagonalProjector,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end JonesStateChecks

end LeanPolar
