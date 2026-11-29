module

public import LeanPolar.Jones.InducedMueller
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convention-fixed quarter-wave Jones devices

The two diagonal Jones matrices below encode algebraic retardances with
opposite signs. Under LeanPolar's fixed coherency convention,
`diag(1, i)` sends the `+45 degree` Stokes state to `S3 = +1`, while
`diag(1, -i)` sends it to `S3 = -1`.

These are exact algebraic devices. The names do not assert a laboratory
handedness convention, passivity calibration, manufacturing tolerance, or
spectral response.
-/

@[expose] public section

namespace LeanPolar

namespace JonesMat

/-- Algebraic `+pi/2` diagonal retarder. -/
def quarterWavePlus : JonesMat :=
  !![(1 : ℂ), 0; 0, Complex.I]

/-- Algebraic `-pi/2` diagonal retarder. -/
def quarterWaveMinus : JonesMat :=
  !![(1 : ℂ), 0; 0, -Complex.I]

/-- Explicit Mueller coordinates induced by `quarterWavePlus`. -/
noncomputable def quarterWavePlusMueller : MuellerMatrix :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1
    else if i.val = 2 ∧ j.val = 3 then -1
    else if i.val = 3 ∧ j.val = 2 then 1
    else 0

/-- Explicit Mueller coordinates induced by `quarterWaveMinus`. -/
noncomputable def quarterWaveMinusMueller : MuellerMatrix :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then 1
    else if i.val = 2 ∧ j.val = 3 then 1
    else if i.val = 3 ∧ j.val = 2 then -1
    else 0

/-- The positive-retardance Jones device induces the stated Mueller matrix. -/
theorem inducedMueller_quarterWavePlus :
    inducedMueller quarterWavePlus = quarterWavePlusMueller := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [quarterWavePlus, actStokes, actCoherency, MuellerMatrix.act,
      quarterWavePlusMueller, Stokes.toCoherency, Coherency.toStokes,
      Stokes.coordinates, Matrix.mul_apply, Matrix.conjTranspose,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ] ;
      ring

/-- The negative-retardance Jones device induces the stated Mueller matrix. -/
theorem inducedMueller_quarterWaveMinus :
    inducedMueller quarterWaveMinus = quarterWaveMinusMueller := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [quarterWaveMinus, actStokes, actCoherency, MuellerMatrix.act,
      quarterWaveMinusMueller, Stokes.toCoherency, Coherency.toStokes,
      Stokes.coordinates, Matrix.mul_apply, Matrix.conjTranspose,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_succ] ;
      ring

/-- The two induced endpoints are genuinely distinct. -/
theorem inducedMueller_quarterWavePlus_ne_minus :
    inducedMueller quarterWavePlus ≠ inducedMueller quarterWaveMinus := by
  rw [inducedMueller_quarterWavePlus, inducedMueller_quarterWaveMinus]
  intro h
  have h23 := congrFun (congrFun h (2 : Fin 4)) (3 : Fin 4)
  norm_num [quarterWavePlusMueller, quarterWaveMinusMueller] at h23

/-- Positive algebraic quarter-wave retardance maps diagonal linear
polarization to the repository's `S3 = +1` circular state. -/
theorem quarterWavePlus_diagonal :
    actStokes quarterWavePlus Stokes.diagonal = Stokes.rightCircular := by
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [quarterWavePlus, actStokes, actCoherency, Stokes.toCoherency,
      Coherency.toStokes, Stokes.diagonal, Stokes.rightCircular,
      Stokes.coordinates, Matrix.mul_apply, Matrix.conjTranspose,
      Fin.sum_univ_two]

/-- Negative algebraic quarter-wave retardance maps diagonal linear
polarization to the repository's `S3 = -1` circular state. -/
theorem quarterWaveMinus_diagonal :
    actStokes quarterWaveMinus Stokes.diagonal = Stokes.leftCircular := by
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [quarterWaveMinus, actStokes, actCoherency, Stokes.toCoherency,
      Coherency.toStokes, Stokes.diagonal, Stokes.leftCircular,
      Stokes.coordinates, Matrix.mul_apply, Matrix.conjTranspose,
      Fin.sum_univ_two]

end JonesMat

end LeanPolar
