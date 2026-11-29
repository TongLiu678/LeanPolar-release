module

public import LeanPolar.Jones.StandardDevices
public import LeanPolar.Jones.State
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parameterized Jones devices

This module fixes two related rotation conventions for column Jones vectors.
`activeRotation theta` actively rotates a vector counterclockwise in the
ordered Jones basis.  `passiveBasisRotation theta = activeRotation (-theta)`
instead changes coordinates to a basis whose axes were rotated
counterclockwise by `theta`.

Matrix actions are right-to-left: if a field meets `J1` first and `J2`
second, the combined Jones matrix is `J2 * J1`.  Accordingly, a linear
retarder with laboratory-axis angle `axis` is

`R_active(axis) * diag(1, phase(retardance)) * R_passive(axis)`.

The circular names below use only LeanPolar's fixed algebraic convention
`S₃ = -2 im(C₀₁)`.  They do not identify laboratory handedness without extra
propagation, viewing, and time-harmonic conventions.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesVec

/-- Unit Jones vector along the real linear-polarization axis `theta`. -/
noncomputable def linearAxis (theta : ℝ) : JonesVec :=
  ![(Real.cos theta : ℂ), (Real.sin theta : ℂ)]

/-- Every real linear-axis Jones vector has unit intensity. -/
@[simp]
theorem linearAxis_intensity (theta : ℝ) :
    (linearAxis theta).intensity = 1 := by
  simp only [linearAxis, intensity, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Complex.normSq_ofReal, Complex.normSq_ofReal]
  nlinarith [Real.sin_sq_add_cos_sq theta]

/-- Complex scalar multiplication scales Jones intensity by squared modulus. -/
theorem intensity_smul (scale : ℂ) (psi : JonesVec) :
    (scale • psi).intensity = Complex.normSq scale * psi.intensity := by
  simp [intensity, Fin.sum_univ_two, Complex.normSq_mul]
  ring

end JonesVec

namespace JonesMat

/-- Active counterclockwise rotation of a column Jones vector. -/
noncomputable def activeRotation (theta : ℝ) : JonesMat :=
  !![(Real.cos theta : ℂ), -(Real.sin theta : ℂ);
      (Real.sin theta : ℂ), (Real.cos theta : ℂ)]

/-- Passive coordinate change to axes rotated counterclockwise by `theta`. -/
noncomputable def passiveBasisRotation (theta : ℝ) : JonesMat :=
  activeRotation (-theta)

theorem passiveBasisRotation_eq_matrix (theta : ℝ) :
    passiveBasisRotation theta =
      !![(Real.cos theta : ℂ), (Real.sin theta : ℂ);
          -(Real.sin theta : ℂ), (Real.cos theta : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [passiveBasisRotation, activeRotation]

@[simp]
theorem activeRotation_zero : activeRotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [activeRotation]

@[simp]
theorem passiveBasisRotation_zero : passiveBasisRotation 0 = 1 := by
  simp [passiveBasisRotation]

/-- Active and passive rotations by the same angle cancel. -/
theorem activeRotation_mul_passiveBasisRotation (theta : ℝ) :
    activeRotation theta * passiveBasisRotation theta = 1 := by
  rw [passiveBasisRotation_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [activeRotation, Matrix.mul_apply, Fin.sum_univ_two];
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re];
      nlinarith [Real.sin_sq_add_cos_sq theta]

/-- The same cancellation law in the opposite order. -/
theorem passiveBasisRotation_mul_activeRotation (theta : ℝ) :
    passiveBasisRotation theta * activeRotation theta = 1 := by
  rw [passiveBasisRotation_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [activeRotation, Matrix.mul_apply, Fin.sum_univ_two];
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re];
      nlinarith [Real.sin_sq_add_cos_sq theta]

/-- If the field meets `J1` first and `J2` second, its matrix is `J2 * J1`. -/
theorem mulVec_first_then_second (J1 J2 : JonesMat) (psi : JonesVec) :
    Matrix.mulVec (J2 * J1) psi =
      Matrix.mulVec J2 (Matrix.mulVec J1 psi) := by
  simp [Matrix.mulVec_mulVec]

/-- Unit-modulus relative phase assigned to a retarder slow axis. -/
noncomputable def retardancePhase (retardance : ℝ) : ℂ :=
  (Real.cos retardance : ℂ) +
    (Real.sin retardance : ℂ) * Complex.I

/-- A zero-axis linear retarder with fast-axis phase fixed to one. -/
noncomputable def zeroAxisRetarder (retardance : ℝ) : JonesMat :=
  !![(1 : ℂ), 0; 0, retardancePhase retardance]

/-- Linear retarder with arbitrary real axis angle and retardance.

The passive change of basis acts first, then the diagonal phase delay, then
the active rotation returns the result to the laboratory basis. -/
noncomputable def linearRetarder (axis retardance : ℝ) : JonesMat :=
  activeRotation axis * zeroAxisRetarder retardance *
    passiveBasisRotation axis

@[simp]
theorem linearRetarder_zero_axis (retardance : ℝ) :
    linearRetarder 0 retardance = zeroAxisRetarder retardance := by
  simp [linearRetarder]

/-- Fast-axis-X quarter-wave plate with relative phase `+pi/2`. -/
noncomputable def qwpPlus : JonesMat :=
  linearRetarder 0 (Real.pi / 2)

/-- Fast-axis-X quarter-wave plate with relative phase `-pi/2`. -/
noncomputable def qwpMinus : JonesMat :=
  linearRetarder 0 (-(Real.pi / 2))

theorem qwpPlus_eq_diagonal :
    qwpPlus = !![(1 : ℂ), 0; 0, Complex.I] := by
  rw [qwpPlus, linearRetarder_zero_axis]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroAxisRetarder, retardancePhase]

theorem qwpMinus_eq_diagonal :
    qwpMinus = !![(1 : ℂ), 0; 0, -Complex.I] := by
  rw [qwpMinus, linearRetarder_zero_axis]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroAxisRetarder, retardancePhase]

/-- Ideal linear-polarizer projector for arbitrary analyzer angle `theta`. -/
noncomputable def linearProjector (theta : ℝ) : JonesMat :=
  JonesVec.toCoherency (JonesVec.linearAxis theta)

theorem linearProjector_eq_matrix (theta : ℝ) :
    linearProjector theta =
      !![((Real.cos theta) ^ 2 : ℂ),
          ((Real.cos theta * Real.sin theta : ℝ) : ℂ);
          ((Real.cos theta * Real.sin theta : ℝ) : ℂ),
          ((Real.sin theta) ^ 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [linearProjector, JonesVec.toCoherency, JonesVec.linearAxis,
        pow_two] <;>
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re] <;>
      ring

/-- An arbitrary ideal linear projector is positive semidefinite. -/
theorem linearProjector_posSemidef (theta : ℝ) :
    (linearProjector theta).PosSemidef :=
  JonesVec.toCoherency_posSemidef (JonesVec.linearAxis theta)

/-- An arbitrary ideal linear projector is Hermitian. -/
theorem linearProjector_isHermitian (theta : ℝ) :
    (linearProjector theta).IsHermitian :=
  (linearProjector_posSemidef theta).isHermitian

/-- Unit normalization makes every arbitrary-angle linear projector idempotent. -/
theorem linearProjector_mul_self (theta : ℝ) :
    linearProjector theta * linearProjector theta = linearProjector theta := by
  have hdot :
      (star (JonesVec.linearAxis theta) ⬝ᵥ JonesVec.linearAxis theta) =
        (1 : ℂ) := by
    apply Complex.ext
    · simp [JonesVec.linearAxis, dotProduct, Fin.sum_univ_two]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re]
      nlinarith [Real.sin_sq_add_cos_sq theta]
    · simp [JonesVec.linearAxis, dotProduct, Fin.sum_univ_two]
  unfold linearProjector JonesVec.toCoherency
  rw [Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]

/-- Projecting a linear state at `phi` onto angle `theta` gives the expected
real overlap amplitude `cos (phi - theta)`. -/
theorem linearProjector_mulVec_linearAxis (theta phi : ℝ) :
    Matrix.mulVec (linearProjector theta) (JonesVec.linearAxis phi) =
      (Real.cos (phi - theta) : ℂ) • JonesVec.linearAxis theta := by
  funext i
  fin_cases i
  all_goals
    apply Complex.ext <;>
      simp [linearProjector, JonesVec.toCoherency, JonesVec.linearAxis,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_sub];
      ring

/-- General Jones-vector form of Malus' law. -/
theorem malus_law (theta phi : ℝ) :
    JonesVec.intensity
        (Matrix.mulVec (linearProjector theta) (JonesVec.linearAxis phi)) =
      Real.cos (phi - theta) ^ 2 := by
  rw [linearProjector_mulVec_linearAxis]
  rw [JonesVec.intensity_smul, Complex.normSq_ofReal,
    JonesVec.linearAxis_intensity]
  ring

/-- General Stokes-analyzer form of Malus' law for a unit pure linear input. -/
theorem analyzerIntensity_linearProjector_linearAxis (theta phi : ℝ) :
    analyzerIntensity (linearProjector theta)
        (JonesVec.toStokes (JonesVec.linearAxis phi)) =
      Real.cos (phi - theta) ^ 2 := by
  change
    (actStokes (linearProjector theta)
      (JonesVec.toStokes (JonesVec.linearAxis phi))).s0 = _
  rw [← JonesVec.toStokes_mulVec, JonesVec.toStokes_s0]
  exact malus_law theta phi

/-- `QWP-` first, then the `+45 degree` linear projector: the algebraic
`S3 = +1` analyzer chain. -/
noncomputable def rightCircularAnalyzerChain : JonesMat :=
  diagonalProjector * qwpMinus

/-- `QWP+` first, then the `+45 degree` linear projector: the algebraic
`S3 = -1` analyzer chain. -/
noncomputable def leftCircularAnalyzerChain : JonesMat :=
  diagonalProjector * qwpPlus

theorem rightCircularAnalyzerChain_eq_matrix :
    rightCircularAnalyzerChain =
      !![((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ) * Complex.I;
          ((1 / 2 : ℝ) : ℂ), -((1 / 2 : ℝ) : ℂ) * Complex.I] := by
  rw [rightCircularAnalyzerChain, qwpMinus_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalProjector, Matrix.mul_apply, Fin.sum_univ_two]

theorem leftCircularAnalyzerChain_eq_matrix :
    leftCircularAnalyzerChain =
      !![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * Complex.I;
          ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * Complex.I] := by
  rw [leftCircularAnalyzerChain, qwpPlus_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diagonalProjector, Matrix.mul_apply, Fin.sum_univ_two]

/-- The right chain has the right-circular projector as its input Gram matrix. -/
theorem rightCircularAnalyzerChain_gram :
    rightCircularAnalyzerChain.conjTranspose * rightCircularAnalyzerChain =
      rightCircularProjector := by
  rw [rightCircularAnalyzerChain_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      norm_num [rightCircularProjector, Matrix.mul_apply,
        Matrix.conjTranspose, Complex.star_def, Fin.sum_univ_two]

/-- The left chain has the left-circular projector as its input Gram matrix. -/
theorem leftCircularAnalyzerChain_gram :
    leftCircularAnalyzerChain.conjTranspose * leftCircularAnalyzerChain =
      leftCircularProjector := by
  rw [leftCircularAnalyzerChain_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      norm_num [leftCircularProjector, Matrix.mul_apply,
        Matrix.conjTranspose, Complex.star_def, Fin.sum_univ_two]

theorem rightCircularAnalyzerChain_measurement_eq (s : Stokes) :
    analyzerIntensity rightCircularAnalyzerChain s =
      analyzerIntensity rightCircularProjector s := by
  rw [rightCircularAnalyzerChain_eq_matrix,
    analyzerIntensity_rightCircular]
  simp [analyzerIntensity, actStokes, actCoherency, Stokes.toCoherency,
    Coherency.toStokes, Matrix.mul_apply, Matrix.conjTranspose,
    Fin.sum_univ_two]
  ring

theorem leftCircularAnalyzerChain_measurement_eq (s : Stokes) :
    analyzerIntensity leftCircularAnalyzerChain s =
      analyzerIntensity leftCircularProjector s := by
  rw [leftCircularAnalyzerChain_eq_matrix,
    analyzerIntensity_leftCircular]
  simp [analyzerIntensity, actStokes, actCoherency, Stokes.toCoherency,
    Coherency.toStokes, Matrix.mul_apply, Matrix.conjTranspose,
    Fin.sum_univ_two]
  ring

/-- The two physical chains recover LeanPolar's signed algebraic `S3`. -/
theorem circularAnalyzerChains_recover_s3 (s : Stokes) :
    analyzerIntensity rightCircularAnalyzerChain s -
        analyzerIntensity leftCircularAnalyzerChain s = s.s3 := by
  rw [rightCircularAnalyzerChain_measurement_eq,
    leftCircularAnalyzerChain_measurement_eq,
    analyzerIntensity_rightCircular, analyzerIntensity_leftCircular]
  ring

/-- Order canary: moving the `QWP-` after the diagonal polarizer changes the
Jones matrix. -/
theorem diagonalProjector_qwpMinus_ne_qwpMinus_diagonalProjector :
    diagonalProjector * qwpMinus ≠ qwpMinus * diagonalProjector := by
  intro h
  rw [qwpMinus_eq_diagonal] at h
  have h01 := congrArg (fun J : JonesMat => (J 0 1).re) h
  norm_num [diagonalProjector, Matrix.mul_apply, Fin.sum_univ_two] at h01

end JonesMat

end LeanPolar
