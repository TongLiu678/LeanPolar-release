module

public import LeanPolar.Jones.StateAction
public import LeanPolar.Jones.StandardDevices
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Regression checks for Jones-vector state propagation

These checks connect direct Jones-vector propagation to the existing
coherency and induced-Stokes actions. Circular labels use LeanPolar's fixed
algebraic convention: the upper-right coherency entry is
`(S₂ - i S₃) / 2`, so the quarter-wave fixture below has `S₃ = +1/2`.
-/

@[expose] public section

namespace LeanPolar

namespace JonesStateActionChecks

/-- Algebraic +π/2 diagonal retarder fixture used by the order-sensitive checks. -/
def quarterWavePlusJones : JonesMat :=
  !![(1 : ℂ), 0; 0, Complex.I]

theorem identity_state_action (ψ : JonesVec) :
    JonesVec.toStokes (Matrix.mulVec (1 : JonesMat) ψ) =
      JonesVec.toStokes ψ := by
  rw [JonesVec.toStokes_mulVec, JonesMat.actStokes_one]

noncomputable def diagonalJonesState : JonesVec :=
  ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]

noncomputable def quarterWaveDiagonalJonesState : JonesVec :=
  ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * Complex.I]

theorem diagonalProjector_horizontal_state :
    Matrix.mulVec JonesMat.diagonalProjector JonesVec.horizontal =
      diagonalJonesState := by
  funext i
  fin_cases i <;>
    norm_num [JonesMat.diagonalProjector, JonesVec.horizontal,
      diagonalJonesState, Matrix.mulVec, Fin.sum_univ_two]

theorem quarterWavePlusJones_diagonal_state :
    Matrix.mulVec quarterWavePlusJones diagonalJonesState =
      quarterWaveDiagonalJonesState := by
  funext i
  fin_cases i <;>
    norm_num [quarterWavePlusJones, diagonalJonesState,
      quarterWaveDiagonalJonesState, Matrix.mulVec, Fin.sum_univ_two];
    ring

theorem quarterWavePlusJones_horizontal_state :
    Matrix.mulVec quarterWavePlusJones JonesVec.horizontal =
      JonesVec.horizontal := by
  funext i
  fin_cases i <;>
    norm_num [quarterWavePlusJones, JonesVec.horizontal,
      Matrix.mulVec, Fin.sum_univ_two]

theorem diagonalJonesState_toStokes :
    JonesVec.toStokes diagonalJonesState =
      ⟨(1 / 2 : ℝ), 0, (1 / 2 : ℝ), 0⟩ := by
  ext <;>
    norm_num [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      diagonalJonesState, Matrix.vecMulVec_apply]

theorem quarterWaveDiagonalJonesState_toStokes :
    JonesVec.toStokes quarterWaveDiagonalJonesState =
      ⟨(1 / 2 : ℝ), 0, 0, (1 / 2 : ℝ)⟩ := by
  ext <;>
    norm_num [JonesVec.toStokes, JonesVec.toCoherency, Coherency.toStokes,
      quarterWaveDiagonalJonesState, Matrix.vecMulVec_apply]

theorem diagonalProjector_on_horizontal :
    JonesVec.toStokes
        (Matrix.mulVec JonesMat.diagonalProjector JonesVec.horizontal) =
      ⟨(1 / 2 : ℝ), 0, (1 / 2 : ℝ), 0⟩ := by
  rw [diagonalProjector_horizontal_state, diagonalJonesState_toStokes]

/-- `P_D H = (1/2,1/2)` is intentionally not normalized. Applying
`diag(1,i)` therefore gives `(1/2,i/2)` and `S₃ = +1/2`, not `+1`. -/
theorem quarterWavePlate_after_diagonal :
    JonesVec.toStokes
        (Matrix.mulVec quarterWavePlusJones
          (Matrix.mulVec JonesMat.diagonalProjector JonesVec.horizontal)) =
      ⟨(1 / 2 : ℝ), 0, 0, (1 / 2 : ℝ)⟩ := by
  rw [diagonalProjector_horizontal_state,
    quarterWavePlusJones_diagonal_state,
    quarterWaveDiagonalJonesState_toStokes]

theorem diagonal_after_quarterWavePlate :
    JonesVec.toStokes
        (Matrix.mulVec JonesMat.diagonalProjector
          (Matrix.mulVec quarterWavePlusJones JonesVec.horizontal)) =
      ⟨(1 / 2 : ℝ), 0, (1 / 2 : ℝ), 0⟩ := by
  rw [quarterWavePlusJones_horizontal_state,
    diagonalProjector_on_horizontal]

theorem quarterWavePlusJones_diagonalProjector_not_commute :
    quarterWavePlusJones * JonesMat.diagonalProjector ≠
      JonesMat.diagonalProjector * quarterWavePlusJones := by
  intro h
  have h01 := congrArg (fun J : JonesMat => (J 0 1).re) h
  norm_num [quarterWavePlusJones, JonesMat.diagonalProjector,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem quarterWavePlusJones_diagonal_state_order_not_commute :
    JonesVec.toStokes
        (Matrix.mulVec quarterWavePlusJones
          (Matrix.mulVec JonesMat.diagonalProjector JonesVec.horizontal)) ≠
      JonesVec.toStokes
        (Matrix.mulVec JonesMat.diagonalProjector
          (Matrix.mulVec quarterWavePlusJones JonesVec.horizontal)) := by
  rw [quarterWavePlate_after_diagonal, diagonal_after_quarterWavePlate]
  intro h
  have hs2 := congrArg Stokes.s2 h
  norm_num at hs2

/-- If light first crosses `J₁` and then `J₂`, its total Jones matrix is
`J₂ * J₁`; the direct vector computation agrees with sequential Stokes
propagation. -/
theorem mulVec_composition_order (J₁ J₂ : JonesMat) (ψ : JonesVec) :
    JonesVec.toStokes (Matrix.mulVec (J₂ * J₁) ψ) =
      JonesMat.actStokes J₂
        (JonesMat.actStokes J₁ (JonesVec.toStokes ψ)) := by
  rw [JonesVec.toStokes_mulVec, JonesMat.actStokes_mul]

theorem mulVec_composition_exact (J₁ J₂ : JonesMat) (ψ : JonesVec) :
    Matrix.mulVec (J₂ * J₁) ψ =
      Matrix.mulVec J₂ (Matrix.mulVec J₁ ψ) := by
  exact (Matrix.mulVec_mulVec ψ J₂ J₁).symm

end JonesStateActionChecks

end LeanPolar
