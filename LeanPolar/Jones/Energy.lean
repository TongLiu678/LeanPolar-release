module

public import LeanPolar.Jones.ParameterizedDevices
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Energy conditions for deterministic Jones devices

This module separates two matrix-level device conditions from their
observable consequences on Jones-vector intensity.

* `IsLossless J` means `Jᴴ J = I`.
* `IsPassive J` means the Hermitian defect `I - Jᴴ J` is positive
  semidefinite.

Both predicates are structural: they inspect the Jones matrix rather than
merely postulating the desired inequality for every input.  The bridge to the
operational statements is the exact quadratic-form identity proved below.

The word "intensity" here means the squared norm of the two-component Jones
phasor.  No claim about Poynting flux, impedance normalization, gain media, or
laboratory power calibration is made without additional physical hypotheses.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesMat

/-- A Jones element is lossless when its columns form a unitary frame. -/
def IsLossless (J : JonesMat) : Prop :=
  J.conjTranspose * J = 1

/-- A Jones element is passive/contractive when `I - Jᴴ J` is positive
semidefinite. -/
def IsPassive (J : JonesMat) : Prop :=
  (1 - J.conjTranspose * J).PosSemidef

/-- Operational intensity preservation, kept distinct from the structural
lossless predicate. -/
def IsIntensityPreserving (J : JonesMat) : Prop :=
  ∀ psi : JonesVec,
    JonesVec.intensity (Matrix.mulVec J psi) = JonesVec.intensity psi

/-- Operational intensity monotonicity, kept distinct from the structural
passivity predicate. -/
def IsIntensityNonincreasing (J : JonesMat) : Prop :=
  ∀ psi : JonesVec,
    JonesVec.intensity (Matrix.mulVec J psi) ≤ JonesVec.intensity psi

/-- The Hermitian self-inner product of a Jones vector is its real intensity,
embedded in the complex numbers. -/
@[simp]
theorem star_dotProduct_self_eq_intensity (psi : JonesVec) :
    star psi ⬝ᵥ psi = (JonesVec.intensity psi : ℂ) := by
  simp only [dotProduct, JonesVec.intensity, Fin.sum_univ_two,
    Pi.star_apply]
  change
    (starRingEnd ℂ) (psi 0) * psi 0 +
        (starRingEnd ℂ) (psi 1) * psi 1 =
      ((Complex.normSq (psi 0) + Complex.normSq (psi 1) : ℝ) : ℂ)
  rw [← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_conj_mul_self]
  norm_num

/-- Exact quadratic-form expression for the output intensity of a Jones
device. -/
theorem intensity_mulVec_eq_quadraticForm (J : JonesMat) (psi : JonesVec) :
    (JonesVec.intensity (Matrix.mulVec J psi) : ℂ) =
      star psi ⬝ᵥ (Matrix.mulVec (J.conjTranspose * J) psi) := by
  rw [← star_dotProduct_self_eq_intensity]
  have hinner :
      star psi ⬝ᵥ (Matrix.mulVec (J.conjTranspose * J) psi) =
        star (Matrix.mulVec J psi) ⬝ᵥ Matrix.mulVec J psi := by
    conv_lhs =>
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
  exact hinner.symm

/-- The quadratic form of the passivity defect is exactly the lost Jones
intensity. -/
theorem passiveDefect_quadraticForm (J : JonesMat) (psi : JonesVec) :
    star psi ⬝ᵥ
        (Matrix.mulVec (1 - J.conjTranspose * J) psi) =
      ((JonesVec.intensity psi -
        JonesVec.intensity (Matrix.mulVec J psi) : ℝ) : ℂ) := by
  calc
    star psi ⬝ᵥ
          (Matrix.mulVec (1 - J.conjTranspose * J) psi) =
        star psi ⬝ᵥ
          (psi - Matrix.mulVec (J.conjTranspose * J) psi) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    _ = star psi ⬝ᵥ psi -
          star psi ⬝ᵥ Matrix.mulVec (J.conjTranspose * J) psi := by
            simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
            ring
    _ = ((JonesVec.intensity psi -
          JonesVec.intensity (Matrix.mulVec J psi) : ℝ) : ℂ) := by
            rw [star_dotProduct_self_eq_intensity,
              ← intensity_mulVec_eq_quadraticForm]
            norm_num

namespace IsLossless

/-- A structurally lossless Jones element preserves every Jones intensity. -/
theorem intensity_eq {J : JonesMat} (hJ : IsLossless J) (psi : JonesVec) :
    JonesVec.intensity (Matrix.mulVec J psi) = JonesVec.intensity psi := by
  have hq := intensity_mulVec_eq_quadraticForm J psi
  rw [hJ] at hq
  rw [Matrix.one_mulVec, star_dotProduct_self_eq_intensity] at hq
  exact Complex.ofReal_injective hq

/-- The structural lossless condition entails the operational predicate for
every Jones input. -/
theorem isIntensityPreserving {J : JonesMat} (hJ : IsLossless J) :
    IsIntensityPreserving J := by
  intro psi
  exact hJ.intensity_eq psi

/-- Every structurally lossless Jones element is structurally passive. -/
theorem isPassive {J : JonesMat} (hJ : IsLossless J) : IsPassive J := by
  rw [IsPassive, hJ]
  simpa using (Matrix.PosSemidef.zero :
    (0 : JonesMat).PosSemidef)

/-- Lossless elements compose in optical order: `J1` first, then `J2`, gives
`J2 * J1`. -/
theorem mul {J1 J2 : JonesMat} (hJ1 : IsLossless J1)
    (hJ2 : IsLossless J2) : IsLossless (J2 * J1) := by
  rw [IsLossless, Matrix.conjTranspose_mul]
  calc
    J1.conjTranspose * J2.conjTranspose * (J2 * J1) =
        J1.conjTranspose * (J2.conjTranspose * J2) * J1 := by
          noncomm_ring
    _ = J1.conjTranspose * J1 := by rw [hJ2]; simp
    _ = 1 := hJ1

end IsLossless

namespace IsPassive

/-- A structurally passive Jones element never increases Jones intensity. -/
theorem intensity_le {J : JonesMat} (hJ : IsPassive J) (psi : JonesVec) :
    JonesVec.intensity (Matrix.mulVec J psi) ≤ JonesVec.intensity psi := by
  have hq := hJ.dotProduct_mulVec_nonneg psi
  rw [passiveDefect_quadraticForm] at hq
  exact sub_nonneg.mp (Complex.zero_le_real.mp hq)

/-- The structural passivity condition entails the operational predicate for
every Jones input. -/
theorem isIntensityNonincreasing {J : JonesMat} (hJ : IsPassive J) :
    IsIntensityNonincreasing J := by
  intro psi
  exact hJ.intensity_le psi

/-- Passive elements compose in optical order: `J1` first, then `J2`, gives
`J2 * J1`. -/
theorem mul {J1 J2 : JonesMat} (hJ1 : IsPassive J1)
    (hJ2 : IsPassive J2) : IsPassive (J2 * J1) := by
  have htransport :
      (J1.conjTranspose * (1 - J2.conjTranspose * J2) * J1).PosSemidef :=
    hJ2.conjTranspose_mul_mul_same J1
  have hsum := hJ1.add htransport
  rw [IsPassive, Matrix.conjTranspose_mul]
  convert hsum using 1
  noncomm_ring

end IsPassive

namespace IsIntensityPreserving

/-- Operational intensity preservation composes in optical order. -/
theorem mul {J1 J2 : JonesMat} (hJ1 : IsIntensityPreserving J1)
    (hJ2 : IsIntensityPreserving J2) :
    IsIntensityPreserving (J2 * J1) := by
  intro psi
  rw [mulVec_first_then_second, hJ2, hJ1]

end IsIntensityPreserving

namespace IsIntensityNonincreasing

/-- Operational intensity monotonicity composes in optical order. -/
theorem mul {J1 J2 : JonesMat} (hJ1 : IsIntensityNonincreasing J1)
    (hJ2 : IsIntensityNonincreasing J2) :
    IsIntensityNonincreasing (J2 * J1) := by
  intro psi
  rw [mulVec_first_then_second]
  exact (hJ2 (Matrix.mulVec J1 psi)).trans (hJ1 psi)

end IsIntensityNonincreasing

theorem isLossless_one : IsLossless (1 : JonesMat) := by
  simp [IsLossless]

theorem isPassive_one : IsPassive (1 : JonesMat) :=
  isLossless_one.isPassive

/-- For real active rotations, the conjugate transpose is the corresponding
passive basis rotation. -/
theorem activeRotation_conjTranspose (theta : ℝ) :
    (activeRotation theta).conjTranspose = passiveBasisRotation theta := by
  have hcos :
      (starRingEnd ℂ) (Complex.cos (theta : ℂ)) =
        Complex.cos (theta : ℂ) := by
    rw [← Complex.cos_conj]
    simp
  have hsin :
      (starRingEnd ℂ) (Complex.sin (theta : ℂ)) =
        Complex.sin (theta : ℂ) := by
    rw [← Complex.sin_conj]
    simp
  rw [passiveBasisRotation_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [activeRotation, Matrix.conjTranspose, hcos, hsin]

theorem activeRotation_isLossless (theta : ℝ) :
    IsLossless (activeRotation theta) := by
  rw [IsLossless, activeRotation_conjTranspose]
  exact passiveBasisRotation_mul_activeRotation theta

theorem passiveBasisRotation_isLossless (theta : ℝ) :
    IsLossless (passiveBasisRotation theta) := by
  simp only [passiveBasisRotation]
  exact activeRotation_isLossless (-theta)

@[simp]
theorem retardancePhase_star_mul_self (retardance : ℝ) :
    (starRingEnd ℂ) (retardancePhase retardance) *
        retardancePhase retardance = 1 := by
  have hnorm : Complex.normSq (retardancePhase retardance) = 1 := by
    rw [retardancePhase, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq retardance]
  change
    (starRingEnd ℂ) (retardancePhase retardance) *
        retardancePhase retardance = 1
  rw [← Complex.normSq_eq_conj_mul_self, hnorm]
  norm_num

theorem zeroAxisRetarder_isLossless (retardance : ℝ) :
    IsLossless (zeroAxisRetarder retardance) := by
  rw [IsLossless]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zeroAxisRetarder, Matrix.conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem linearRetarder_isLossless (axis retardance : ℝ) :
    IsLossless (linearRetarder axis retardance) := by
  have hPassive := passiveBasisRotation_isLossless axis
  have hDelay := zeroAxisRetarder_isLossless retardance
  have hActive := activeRotation_isLossless axis
  simpa only [linearRetarder, Matrix.mul_assoc] using
    (hPassive.mul hDelay).mul hActive

/-- Unit vector orthogonal to the real linear axis at `theta`. -/
noncomputable def orthogonalLinearAxis (theta : ℝ) : JonesVec :=
  ![-(Real.sin theta : ℂ), (Real.cos theta : ℂ)]

/-- The passivity defect of an ideal linear projector is the coherency matrix
of its orthogonal unit axis. -/
theorem one_sub_linearProjector_eq_orthogonalCoherency (theta : ℝ) :
    1 - linearProjector theta =
      JonesVec.toCoherency (orthogonalLinearAxis theta) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [linearProjector, JonesVec.toCoherency, JonesVec.linearAxis,
        orthogonalLinearAxis] ;
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.ofReal_re] ;
      nlinarith [Real.sin_sq_add_cos_sq theta]

theorem linearProjector_isPassive (theta : ℝ) :
    IsPassive (linearProjector theta) := by
  rw [IsPassive]
  rw [linearProjector_isHermitian theta]
  rw [linearProjector_mul_self theta]
  rw [one_sub_linearProjector_eq_orthogonalCoherency]
  exact JonesVec.toCoherency_posSemidef (orthogonalLinearAxis theta)

end JonesMat

end LeanPolar
