module

public import LeanPolar.Maxwell.PhyslibSmoothMaxwell
public import LeanPolar.Maxwell.SignedEllipse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A nonzero travelling phasor checked with actual spatial derivatives

The normalized vacuum wave has frequency and wave number one. Its spatial
carrier is `exp(-i x₀)` and the retained time carrier is `exp(+i t)`.
The curl below is Physlib's ordinary spatial derivative, not a rescaled
wave-vector operator. The regression explicitly rejects the former missing-i
equations at the origin.
-/

@[expose] public section

namespace LeanPolar.MaxwellBridge
open Physlib
noncomputable section

def travelingCarrier (x : PhyslibSpace) : ℂ :=
  (Real.cos (x 0) : ℂ) - Complex.I * (Real.sin (x 0) : ℂ)

def travelingElectric : ComplexSpatialField :=
  fun x => ![0, travelingCarrier x, 0]

def travelingMagnetic : ComplexSpatialField :=
  fun x => ![0, 0, travelingCarrier x]

theorem travelingCarrier_eq_exp (x : PhyslibSpace) :
    travelingCarrier x = Complex.exp (-Complex.I * (x 0 : ℂ)) := by
  rw [show -Complex.I * (x 0 : ℂ) = ((-x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  simp [travelingCarrier]
  ring

theorem traveling_deriv_cos (i : Fin 3) (x : PhyslibSpace) :
    Space.deriv i (fun y : PhyslibSpace => Real.cos (y 0)) x =
      -Real.sin (x 0) * (if i = 0 then 1 else 0) := by
  rw [Space.deriv_eq, fderiv_cos (by fun_prop)]
  simp only [smul_apply, smul_eq_mul]
  rw [← Space.deriv_eq, Space.deriv_component]

theorem traveling_deriv_sin (i : Fin 3) (x : PhyslibSpace) :
    Space.deriv i (fun y : PhyslibSpace => Real.sin (y 0)) x =
      Real.cos (x 0) * (if i = 0 then 1 else 0) := by
  rw [Space.deriv_eq, fderiv_sin (by fun_prop)]
  simp only [smul_apply, smul_eq_mul]
  rw [← Space.deriv_eq, Space.deriv_component]

theorem traveling_deriv_neg_sin (i : Fin 3) (x : PhyslibSpace) :
    Space.deriv i (fun y : PhyslibSpace => -Real.sin (y 0)) x =
      -Real.cos (x 0) * (if i = 0 then 1 else 0) := by
  rw [Space.deriv_eq]
  change (fderiv ℝ (-(fun y : PhyslibSpace => Real.sin (y 0))) x) (Space.basis i) = _
  rw [fderiv_neg]
  change -Space.deriv i (fun y : PhyslibSpace => Real.sin (y 0)) x = _
  rw [traveling_deriv_sin]
  ring

theorem travelingElectric_regular : ComplexSpatialRegularity travelingElectric := by
  constructor <;> apply contDiff_euclidean.mpr <;> intro i <;> fin_cases i <;>
    simp [realPartField, imagPartField, travelingElectric, travelingCarrier,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> fun_prop

theorem travelingMagnetic_regular : ComplexSpatialRegularity travelingMagnetic := by
  constructor <;> apply contDiff_euclidean.mpr <;> intro i <;> fin_cases i <;>
    simp [realPartField, imagPartField, travelingMagnetic, travelingCarrier,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> fun_prop

theorem travelingElectric_curl :
    complexCurl travelingElectric = (-Complex.I) • travelingMagnetic := by
  funext x i
  fin_cases i <;>
    simp [complexCurl, Space.curl, realPartField, imagPartField,
      travelingElectric, travelingMagnetic, travelingCarrier,
      traveling_deriv_cos, traveling_deriv_neg_sin, Space.deriv_const,
      Pi.smul_apply, smul_eq_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      mul_sub] <;> ring_nf <;> simp [Complex.I_sq]

theorem travelingMagnetic_curl :
    complexCurl travelingMagnetic = Complex.I • travelingElectric := by
  funext x i
  fin_cases i <;>
    simp [complexCurl, Space.curl, realPartField, imagPartField,
      travelingElectric, travelingMagnetic, travelingCarrier,
      traveling_deriv_cos, traveling_deriv_neg_sin, Space.deriv_const,
      Pi.smul_apply, smul_eq_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      mul_sub] <;> ring_nf <;> simp [Complex.I_sq]

theorem travelingElectric_div : complexDiv travelingElectric = 0 := by
  funext x
  simp [complexDiv, Space.div, realPartField, imagPartField,
    travelingElectric, travelingCarrier, Fin.sum_univ_succ,
    traveling_deriv_cos, traveling_deriv_neg_sin, Space.deriv_const,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem travelingMagnetic_div : complexDiv travelingMagnetic = 0 := by
  funext x
  simp [complexDiv, Space.div, realPartField, imagPartField,
    travelingMagnetic, travelingCarrier, Fin.sum_univ_succ,
    traveling_deriv_cos, traveling_deriv_neg_sin, Space.deriv_const,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

theorem travelingElectric_nonzero : travelingElectric (0 : PhyslibSpace) 1 = 1 := by
  simp [travelingElectric, travelingCarrier]

theorem traveling_old_faraday_rejected :
    complexCurl travelingElectric (0 : PhyslibSpace) 2 ≠
      travelingMagnetic 0 2 := by
  rw [travelingElectric_curl]
  change -Complex.I * travelingCarrier 0 ≠ travelingCarrier 0
  simp [travelingCarrier, Complex.ext_iff]

theorem traveling_old_ampere_rejected :
    complexCurl travelingMagnetic (0 : PhyslibSpace) 1 ≠
      -travelingElectric 0 1 := by
  rw [travelingMagnetic_curl]
  change Complex.I * travelingCarrier 0 ≠ -travelingCarrier 0
  simp [travelingCarrier, Complex.ext_iff]

def travelingCircularElectric : ComplexSpatialField :=
  travelingElectric + Complex.I • travelingMagnetic

def travelingCircularMagnetic : ComplexSpatialField :=
  travelingMagnetic + (-Complex.I) • travelingElectric

theorem travelingCircularElectric_regular :
    ComplexSpatialRegularity travelingCircularElectric :=
  travelingElectric_regular.add (travelingMagnetic_regular.complex_smul Complex.I)

theorem travelingCircularMagnetic_regular :
    ComplexSpatialRegularity travelingCircularMagnetic :=
  travelingMagnetic_regular.add (travelingElectric_regular.complex_smul (-Complex.I))

theorem travelingCircularElectric_curl :
    complexCurl travelingCircularElectric = (-Complex.I) • travelingCircularMagnetic := by
  rw [travelingCircularElectric, complexCurl_add_of_contDiff _ _
    travelingElectric_regular (travelingMagnetic_regular.complex_smul Complex.I)]
  rw [complexCurl_complex_smul_of_contDiff _ _ travelingMagnetic_regular,
    travelingElectric_curl, travelingMagnetic_curl]
  funext x i
  simp [travelingCircularMagnetic, Pi.smul_apply, smul_eq_mul]
  ring

theorem travelingCircularMagnetic_curl :
    complexCurl travelingCircularMagnetic = Complex.I • travelingCircularElectric := by
  rw [travelingCircularMagnetic, complexCurl_add_of_contDiff _ _
    travelingMagnetic_regular (travelingElectric_regular.complex_smul (-Complex.I))]
  rw [complexCurl_complex_smul_of_contDiff _ _ travelingElectric_regular,
    travelingElectric_curl, travelingMagnetic_curl]
  funext x i
  simp [travelingCircularElectric, Pi.smul_apply, smul_eq_mul]
  ring

theorem travelingCircularElectric_div : complexDiv travelingCircularElectric = 0 := by
  rw [travelingCircularElectric, complexDiv_add_of_contDiff _ _
    travelingElectric_regular (travelingMagnetic_regular.complex_smul Complex.I)]
  rw [complexDiv_complex_smul_of_contDiff _ _ travelingMagnetic_regular,
    travelingElectric_div, travelingMagnetic_div]
  simp

theorem travelingCircularMagnetic_div : complexDiv travelingCircularMagnetic = 0 := by
  rw [travelingCircularMagnetic, complexDiv_add_of_contDiff _ _
    travelingMagnetic_regular (travelingElectric_regular.complex_smul (-Complex.I))]
  rw [complexDiv_complex_smul_of_contDiff _ _ travelingElectric_regular,
    travelingElectric_div, travelingMagnetic_div]
  simp

def travelingTimeReconstruction (field : ComplexSpatialField) (t : ℝ)
    (x : PhyslibSpace) (i : Fin 3) : ℝ :=
  (field x i * Complex.exp ((t : ℂ) * Complex.I)).re

theorem travelingElectric_time_y (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingElectric t x 1 = Real.cos (t - x 0) := by
  simp [travelingTimeReconstruction, travelingElectric, travelingCarrier,
    Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Real.cos_sub]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The electric reconstruction is the actual Physlib positive-x harmonic
field, with dimensionless time scaled by the vacuum speed `c`. This equality
does not identify the normalized magnetic amplitude with a dimensional
magnetic field without the corresponding constitutive scaling. -/
theorem travelingElectric_physlib_reconstruction
    (𝓕 : Electromagnetism.FreeSpace) (t : Time) (x : PhyslibSpace) (i : Fin 3) :
    travelingTimeReconstruction travelingElectric ((𝓕.c : ℝ) * t.val) x i =
      Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
        (Electromagnetism.ElectromagneticPotential.harmonicWaveX
          𝓕 1 ![1, 0] ![0, 0]) t x i := by
  induction i using Fin.cases with
  | zero => simp [travelingTimeReconstruction, travelingElectric,
      Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_zero]
  | succ j =>
    rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ
      𝓕 1 (by norm_num) ![1, 0] ![0, 0] t x j]
    fin_cases j
    · simpa using travelingElectric_time_y ((𝓕.c : ℝ) * t.val) x
    · simp [travelingTimeReconstruction, travelingElectric]

theorem travelingCircular_time_y (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingCircularElectric t x 1 = Real.cos (t - x 0) := by
  simpa [travelingTimeReconstruction, travelingCircularElectric,
    travelingMagnetic, Pi.smul_apply, smul_eq_mul] using travelingElectric_time_y t x

theorem travelingCircular_time_z (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingCircularElectric t x 2 = -Real.sin (t - x 0) := by
  simp [travelingTimeReconstruction, travelingCircularElectric, travelingElectric,
    travelingMagnetic, travelingCarrier, Pi.smul_apply, smul_eq_mul,
    Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Real.sin_sub]
  ring

theorem travelingCircular_time_y_deriv (t : ℝ) (x : PhyslibSpace) :
    deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 1) t =
      -Real.sin (t - x 0) := by
  simp only [travelingCircular_time_y]
  simpa using (((hasDerivAt_id t).sub_const (x 0)).cos).deriv

theorem travelingCircular_time_z_deriv (t : ℝ) (x : PhyslibSpace) :
    deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 2) t =
      -Real.cos (t - x 0) := by
  simp only [travelingCircular_time_z]
  simpa using ((((hasDerivAt_id t).sub_const (x 0)).sin).neg).deriv

theorem travelingCircular_oriented_rotation (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingCircularElectric t x 1 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 2) t -
    travelingTimeReconstruction travelingCircularElectric t x 2 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 1) t = -1 := by
  rw [travelingCircular_time_y, travelingCircular_time_z,
    travelingCircular_time_y_deriv, travelingCircular_time_z_deriv]
  nlinarith [Real.sin_sq_add_cos_sq (t - x 0)]

set_option backward.isDefEq.respectTransparency false in
/-- The unnormalized transverse Jones phasor is `(1,i)` at the origin,
so its `S3` is two, not the unit-intensity value one. -/
theorem travelingCircular_origin_s3 :
    (JonesVec.toStokes
      ![travelingCircularElectric (0 : PhyslibSpace) 1,
        travelingCircularElectric (0 : PhyslibSpace) 2]).s3 = 2 := by
  have h1 : travelingCircularElectric (0 : PhyslibSpace) 1 = 1 := by
    change travelingCarrier 0 + Complex.I * 0 = 1
    simp [travelingCarrier]
  have h2 : travelingCircularElectric (0 : PhyslibSpace) 2 = Complex.I := by
    change 0 + Complex.I * travelingCarrier 0 = Complex.I
    simp [travelingCarrier]
  rw [h1, h2]
  rw [JonesVec.toStokes_s3_eq_re_im]
  norm_num

theorem travelingCircular_signed_stokes_regression (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingCircularElectric t x 1 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 2) t -
    travelingTimeReconstruction travelingCircularElectric t x 2 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 1) t =
      -(JonesVec.toStokes
        ![travelingCircularElectric (0 : PhyslibSpace) 1,
          travelingCircularElectric (0 : PhyslibSpace) 2]).s3 / 2 := by
  rw [travelingCircular_oriented_rotation, travelingCircular_origin_s3]
  norm_num

end
end LeanPolar.MaxwellBridge
