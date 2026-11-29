module

public import LeanPolar.Maxwell.PhyslibComplexCalculus
public import LeanPolar.Maxwell.SpatialManufacturedSources
import Mathlib.Tactic.Ring

/-!
# Regularity-indexed spatial Maxwell systems over Physlib

This module makes the Physlib spatial-calculus backend usable for an
arbitrary (possibly spatially varying) bianisotropic medium.  The constitutive
coefficient fields are unrestricted functions; regularity is attached to the
complex fields on which the concrete `Space.curl`/`Space.div` operators act.

The resulting continuity and divergence theorems are genuine Maxwell
identities in the declared frequency-domain convention.  They are not PDE
existence, uniqueness, boundary-value, or numerical-refinement theorems.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Regularity-preserving field algebra -/

@[simp]
theorem realPartField_add (field₁ field₂ : ComplexSpatialField) :
    realPartField (field₁ + field₂) =
      realPartField field₁ + realPartField field₂ := by
  funext x
  ext i
  simp [realPartField]

@[simp]
theorem imagPartField_add (field₁ field₂ : ComplexSpatialField) :
    imagPartField (field₁ + field₂) =
      imagPartField field₁ + imagPartField field₂ := by
  funext x
  ext i
  simp [imagPartField]

@[simp]
theorem realPartField_real_smul (a : ℝ) (field : ComplexSpatialField) :
    realPartField ((a : ℂ) • field) = a • realPartField field := by
  funext x
  ext i
  simp [realPartField]

@[simp]
theorem imagPartField_real_smul (a : ℝ) (field : ComplexSpatialField) :
    imagPartField ((a : ℂ) • field) = a • imagPartField field := by
  funext x
  ext i
  simp [imagPartField]

theorem ComplexSpatialRegularity.add
    {field₁ field₂ : ComplexSpatialField}
    (h₁ : ComplexSpatialRegularity field₁)
    (h₂ : ComplexSpatialRegularity field₂) :
    ComplexSpatialRegularity (field₁ + field₂) := by
  constructor
  · rw [realPartField_add]
    exact h₁.real_contDiff.add h₂.real_contDiff
  · rw [imagPartField_add]
    exact h₁.imag_contDiff.add h₂.imag_contDiff

theorem ComplexSpatialRegularity.real_smul
    (a : ℝ) {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularity field) :
    ComplexSpatialRegularity ((a : ℂ) • field) := by
  constructor
  · rw [realPartField_real_smul]
    exact ContDiff.const_smul a hfield.real_contDiff
  · rw [imagPartField_real_smul]
    exact ContDiff.const_smul a hfield.imag_contDiff


/-! ## Complex-linear concrete curl and divergence laws -/

/-- Complex scalar multiplication mixes the real and imaginary Physlib
components in the usual way. -/
@[simp]
theorem realPartField_complex_smul (a : ℂ) (field : ComplexSpatialField) :
    realPartField (a • field) =
      a.re • realPartField field - a.im • imagPartField field := by
  funext x
  ext i
  simp [realPartField, imagPartField, Complex.mul_re,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

@[simp]
theorem imagPartField_complex_smul (a : ℂ) (field : ComplexSpatialField) :
    imagPartField (a • field) =
      a.re • imagPartField field + a.im • realPartField field := by
  funext x
  ext i
  simp [realPartField, imagPartField, Complex.mul_im,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

/-- Complex scalar multiplication preserves the order-two Physlib regularity
contract used by the concrete curl and divergence operators. -/
theorem ComplexSpatialRegularity.complex_smul
    (a : ℂ) {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularity field) :
    ComplexSpatialRegularity (a • field) := by
  constructor
  · rw [realPartField_complex_smul]
    exact
      (ContDiff.const_smul a.re hfield.real_contDiff).sub
        (ContDiff.const_smul a.im hfield.imag_contDiff)
  · rw [imagPartField_complex_smul]
    exact
      (ContDiff.const_smul a.re hfield.imag_contDiff).add
        (ContDiff.const_smul a.im hfield.real_contDiff)

theorem complexCurl_add_of_contDiff
    (field1 field2 : ComplexSpatialField)
    (h1 : ComplexSpatialRegularity field1)
    (h2 : ComplexSpatialRegularity field2) :
    complexCurl (field1 + field2) =
      complexCurl field1 + complexCurl field2 := by
  have h1r : Differentiable ℝ (realPartField field1) :=
    h1.real_contDiff.differentiable (by norm_num)
  have h2r : Differentiable ℝ (realPartField field2) :=
    h2.real_contDiff.differentiable (by norm_num)
  have h1i : Differentiable ℝ (imagPartField field1) :=
    h1.imag_contDiff.differentiable (by norm_num)
  have h2i : Differentiable ℝ (imagPartField field2) :=
    h2.imag_contDiff.differentiable (by norm_num)
  have hrealParts :
      realPartField (field1 + field2) =
        realPartField field1 + realPartField field2 := by
    funext x
    ext i
    simp [realPartField]
  have himagParts :
      imagPartField (field1 + field2) =
        imagPartField field1 + imagPartField field2 := by
    funext x
    ext i
    simp [imagPartField]
  have hreal :
      Space.curl (realPartField (field1 + field2)) =
        Space.curl (realPartField field1) +
          Space.curl (realPartField field2) := by
    rw [hrealParts]
    exact Space.curl_add _ _ h1r h2r
  have himag :
      Space.curl (imagPartField (field1 + field2)) =
        Space.curl (imagPartField field1) +
          Space.curl (imagPartField field2) := by
    rw [himagParts]
    exact Space.curl_add _ _ h1i h2i
  funext x i
  change
    ((Space.curl (realPartField (field1 + field2)) x) i : ℂ) +
        Complex.I * ((Space.curl (imagPartField (field1 + field2)) x) i : ℂ) =
      complexCurl field1 x i + complexCurl field2 x i
  have hreal_x :
      (Space.curl (realPartField (field1 + field2)) x) i =
        (Space.curl (realPartField field1) x) i +
          (Space.curl (realPartField field2) x) i := by
    simpa using congrArg (fun v => v i) (congrFun hreal x)
  have himag_x :
      (Space.curl (imagPartField (field1 + field2)) x) i =
        (Space.curl (imagPartField field1) x) i +
          (Space.curl (imagPartField field2) x) i := by
    simpa using congrArg (fun v => v i) (congrFun himag x)
  rw [hreal_x, himag_x]
  simp only [complexCurl, Complex.ofReal_add]
  ring

theorem complexCurl_complex_smul_of_contDiff
    (a : ℂ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexCurl (a • field) = a • complexCurl field := by
  have hr : Differentiable ℝ (realPartField field) :=
    hfield.real_contDiff.differentiable (by norm_num)
  have hi : Differentiable ℝ (imagPartField field) :=
    hfield.imag_contDiff.differentiable (by norm_num)
  have hreal :
      Space.curl (realPartField (a • field)) =
        a.re • Space.curl (realPartField field) -
          a.im • Space.curl (imagPartField field) := by
    rw [realPartField_complex_smul]
    calc
      Space.curl (a.re • realPartField field -
          a.im • imagPartField field) =
          Space.curl (a.re • realPartField field) -
            Space.curl (a.im • imagPartField field) := by
              rw [Space.curl_sub] <;> fun_prop
      _ = a.re • Space.curl (realPartField field) -
            a.im • Space.curl (imagPartField field) := by
              rw [Space.curl_smul (realPartField field) a.re hr]
              rw [Space.curl_smul (imagPartField field) a.im hi]
  have himag :
      Space.curl (imagPartField (a • field)) =
        a.re • Space.curl (imagPartField field) +
          a.im • Space.curl (realPartField field) := by
    rw [imagPartField_complex_smul]
    calc
      Space.curl (a.re • imagPartField field +
          a.im • realPartField field) =
          Space.curl (a.re • imagPartField field) +
            Space.curl (a.im • realPartField field) := by
              rw [Space.curl_add] <;> fun_prop
      _ = a.re • Space.curl (imagPartField field) +
            a.im • Space.curl (realPartField field) := by
              rw [Space.curl_smul (imagPartField field) a.re hi]
              rw [Space.curl_smul (realPartField field) a.im hr]
  funext x i
  change
    ((Space.curl (realPartField (a • field)) x) i : ℂ) +
        Complex.I * ((Space.curl (imagPartField (a • field)) x) i : ℂ) =
      a * complexCurl field x i
  have hreal_x :
      (Space.curl (realPartField (a • field)) x) i =
        a.re * (Space.curl (realPartField field) x) i -
          a.im * (Space.curl (imagPartField field) x) i := by
    simpa [Pi.sub_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v => v i) (congrFun hreal x)
  have himag_x :
      (Space.curl (imagPartField (a • field)) x) i =
        a.re * (Space.curl (imagPartField field) x) i +
          a.im * (Space.curl (realPartField field) x) i := by
    simpa [Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v => v i) (congrFun himag x)
  rw [hreal_x, himag_x]
  apply Complex.ext <;>
    simp [complexCurl, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]

theorem complexDiv_complex_smul_of_contDiff
    (a : ℂ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexDiv (a • field) =
      a • complexDiv field := by
  have hr : Differentiable ℝ (realPartField field) :=
    hfield.real_contDiff.differentiable (by norm_num)
  have hi : Differentiable ℝ (imagPartField field) :=
    hfield.imag_contDiff.differentiable (by norm_num)
  have hreal :
      Space.div (realPartField (a • field)) =
        a.re • Space.div (realPartField field) -
          a.im • Space.div (imagPartField field) := by
    rw [realPartField_complex_smul]
    calc
      Space.div (a.re • realPartField field -
          a.im • imagPartField field) =
          Space.div (a.re • realPartField field) -
            Space.div (a.im • imagPartField field) := by
              calc
                Space.div (a.re • realPartField field -
                    a.im • imagPartField field) =
                    Space.div (a.re • realPartField field) +
                      Space.div (-(a.im • imagPartField field)) := by
                        rw [sub_eq_add_neg]
                        exact Space.div_add
                          (a.re • realPartField field)
                          (-(a.im • imagPartField field))
                          (by fun_prop) (by fun_prop)
                _ = Space.div (a.re • realPartField field) -
                      Space.div (a.im • imagPartField field) := by
                        rw [show -(a.im • imagPartField field) =
                          (-a.im) • imagPartField field by simp]
                        rw [Space.div_smul (imagPartField field) (-a.im) hi]
                        simp only [sub_eq_add_neg]
                        rw [Space.div_smul (imagPartField field) a.im hi]
                        simp
      _ = a.re • Space.div (realPartField field) -
            a.im • Space.div (imagPartField field) := by
              rw [Space.div_smul (realPartField field) a.re hr]
              rw [Space.div_smul (imagPartField field) a.im hi]
  have himag :
      Space.div (imagPartField (a • field)) =
        a.re • Space.div (imagPartField field) +
          a.im • Space.div (realPartField field) := by
    rw [imagPartField_complex_smul]
    calc
      Space.div (a.re • imagPartField field +
          a.im • realPartField field) =
          Space.div (a.re • imagPartField field) +
            Space.div (a.im • realPartField field) := by
              rw [Space.div_add] <;> fun_prop
      _ = a.re • Space.div (imagPartField field) +
            a.im • Space.div (realPartField field) := by
              rw [Space.div_smul (imagPartField field) a.re hi]
              rw [Space.div_smul (realPartField field) a.im hr]
  funext x
  change
    (Space.div (realPartField (a • field)) x : ℂ) +
        Complex.I * (Space.div (imagPartField (a • field)) x : ℂ) =
      a * complexDiv field x
  have hreal_x :
      Space.div (realPartField (a • field)) x =
        a.re * Space.div (realPartField field) x -
          a.im * Space.div (imagPartField field) x := by
    simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hreal x
  have himag_x :
      Space.div (imagPartField (a • field)) x =
        a.re * Space.div (imagPartField field) x +
          a.im * Space.div (realPartField field) x := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun himag x
  rw [hreal_x, himag_x]
  apply Complex.ext <;>
    simp [complexDiv, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]

/-! ## Concrete divergence and curl laws -/

theorem complexDiv_add_of_contDiff
    (field₁ field₂ : ComplexSpatialField)
    (h₁ : ComplexSpatialRegularity field₁)
    (h₂ : ComplexSpatialRegularity field₂) :
    complexDiv (field₁ + field₂) =
      complexDiv field₁ + complexDiv field₂ := by
  funext x
  change
    ((Space.div (realPartField (field₁ + field₂)) x : ℂ) +
      Complex.I * (Space.div (imagPartField (field₁ + field₂)) x : ℂ)) =
      (((Space.div (realPartField field₁) x : ℂ) +
          Complex.I * (Space.div (imagPartField field₁) x : ℂ)) +
        ((Space.div (realPartField field₂) x : ℂ) +
          Complex.I * (Space.div (imagPartField field₂) x : ℂ)))
  rw [realPartField_add, imagPartField_add]
  have h₁r : Differentiable ℝ (realPartField field₁) :=
    h₁.real_contDiff.differentiable (by norm_num)
  have h₂r : Differentiable ℝ (realPartField field₂) :=
    h₂.real_contDiff.differentiable (by norm_num)
  have h₁i : Differentiable ℝ (imagPartField field₁) :=
    h₁.imag_contDiff.differentiable (by norm_num)
  have h₂i : Differentiable ℝ (imagPartField field₂) :=
    h₂.imag_contDiff.differentiable (by norm_num)
  have hreal := congrFun
    (Space.div_add (realPartField field₁) (realPartField field₂) h₁r h₂r) x
  have himag := congrFun
    (Space.div_add (imagPartField field₁) (imagPartField field₂) h₁i h₂i) x
  rw [hreal, himag]
  simp [Complex.ofReal_add]
  ring

theorem complexDiv_real_smul_of_contDiff
    (a : ℝ) (field : ComplexSpatialField)
    (hfield : ComplexSpatialRegularity field) :
    complexDiv ((a : ℂ) • field) =
      (a : ℂ) • complexDiv field := by
  funext x
  change
    ((Space.div (realPartField ((a : ℂ) • field)) x : ℂ) +
      Complex.I * (Space.div (imagPartField ((a : ℂ) • field)) x : ℂ)) =
      (a : ℂ) *
        ((Space.div (realPartField field) x : ℂ) +
          Complex.I * (Space.div (imagPartField field) x : ℂ))
  rw [realPartField_real_smul, imagPartField_real_smul]
  have hr : Differentiable ℝ (realPartField field) :=
    hfield.real_contDiff.differentiable (by norm_num)
  have hi : Differentiable ℝ (imagPartField field) :=
    hfield.imag_contDiff.differentiable (by norm_num)
  have hreal := congrFun (Space.div_smul (realPartField field) a hr) x
  have himag := congrFun (Space.div_smul (imagPartField field) a hi) x
  rw [hreal, himag]
  simp only [Pi.smul_apply, smul_eq_mul]
  simp [Complex.ofReal_mul]
  ring

/-! ## Maxwell redundancy at nonzero frequency -/

/-- For a regular electric field, a regular induction field, and nonzero
frequency, Faraday's law already forces the magnetic Gauss law.  This is the
concrete Physlib version of the usual `div (curl E) = 0` argument; it lets a
nonzero-frequency manufactured constructor omit a redundant input. -/
theorem gauss_magnetic_of_faraday
    (omega : ℝ) (electric induction : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (induction_regular : ComplexSpatialRegularity induction)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) • induction x) :
    ∀ x, complexDiv induction x = 0 := by
  have hcurl : complexCurl electric = (-Complex.I * (omega : ℂ)) • induction := by
    funext x
    exact hfaraday x
  intro x
  have hzero : complexDiv ((-Complex.I * (omega : ℂ)) • induction) x = 0 := by
    rw [← hcurl]
    exact complexDiv_complexCurl_of_contDiff electric electric_regular x
  have hscale := congrFun
    (complexDiv_complex_smul_of_contDiff (-Complex.I * (omega : ℂ)) induction induction_regular) x
  have hprod : (-Complex.I * (omega : ℂ)) * complexDiv induction x = 0 := by
    calc
      (-Complex.I * (omega : ℂ)) * complexDiv induction x =
          ((-Complex.I * (omega : ℂ)) • complexDiv induction) x := by
        simp only [Pi.smul_apply, smul_eq_mul]
      _ = complexDiv ((-Complex.I * (omega : ℂ)) • induction) x := by
        simpa only [Pi.smul_apply, smul_eq_mul] using hscale.symm
      _ = 0 := hzero
  have hω : (-Complex.I * (omega : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr homega)
  exact (mul_eq_zero.mp hprod).resolve_left hω

/-! ## A concrete regularity-indexed Maxwell record -/

/-- Ordinary complex spatial Maxwell equations for `exp(+i omega t)`.
Ampere's `J - (-i omega) D` is exactly `J + i omega D`. -/
structure PhyslibSmoothBianisotropicSystem where
  omega : ℝ
  epsilon : PhyslibSpace → ConstitutiveTensor
  mu : PhyslibSpace → ConstitutiveTensor
  xi : PhyslibSpace → ConstitutiveTensor
  zeta : PhyslibSpace → ConstitutiveTensor
  electric : ComplexSpatialField
  magnetic : ComplexSpatialField
  displacement : ComplexSpatialField
  induction : ComplexSpatialField
  charge : PhyslibSpace → ℂ
  current : ComplexSpatialField
  electric_regular : ComplexSpatialRegularity electric
  magnetic_regular : ComplexSpatialRegularity magnetic
  /-- The curl is required to be regular enough for the concrete divergence
  operator to distribute over the Ampere sum.  This is explicit rather than
  silently claiming that the current Physlib API already derives it from a
  lower-order field hypothesis. -/
  magnetic_curl_regular : ComplexSpatialRegularity (complexCurl magnetic)
  displacement_regular : ComplexSpatialRegularity displacement
  induction_regular : ComplexSpatialRegularity induction
  displacement_eq :
    ∀ x,
      displacement x =
        (epsilon x).mulVec (electric x) + (xi x).mulVec (magnetic x)
  induction_eq :
    ∀ x,
      induction x =
        (zeta x).mulVec (electric x) + (mu x).mulVec (magnetic x)
  faraday :
    ∀ x, complexCurl electric x = (-Complex.I * (omega : ℂ)) • induction x
  ampere :
    ∀ x,
      complexCurl magnetic x =
        current x - (-Complex.I * (omega : ℂ)) • displacement x
  gauss_electric :
    ∀ x, complexDiv displacement x = charge x
  gauss_magnetic :
    ∀ x, complexDiv induction x = 0

namespace PhyslibSmoothBianisotropicSystem

/-- Ampere in the usual plus-`i omega` form for the ordinary spatial curl. -/
theorem ampere_plus_imaginary_frequency
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    complexCurl system.magnetic x =
      system.current x + (Complex.I * (system.omega : ℂ)) •
        system.displacement x := by
  simpa only [neg_mul, neg_smul, sub_neg_eq_add] using system.ampere x

/-! ## Manufactured sources for arbitrary coefficient fields -/

/-- Build a regularity-indexed Physlib Maxwell system from arbitrary
coefficient fields and supplied electric/magnetic fields.  The displacement
and induction fields are the constitutive products; charge and current are
the concrete Physlib residual sources.  The two differential compatibility
conditions are the only field equations that must be supplied. -/
def ofManufacturedSources
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) •
          constitutiveInductionField mu zeta electric magnetic x)
    (hgaussMagnetic :
      ∀ x, complexDiv
        (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    PhyslibSmoothBianisotropicSystem where
  omega := omega
  epsilon := epsilon
  mu := mu
  xi := xi
  zeta := zeta
  electric := electric
  magnetic := magnetic
  displacement := constitutiveDisplacementField epsilon xi electric magnetic
  induction := constitutiveInductionField mu zeta electric magnetic
  charge := complexDiv
    (constitutiveDisplacementField epsilon xi electric magnetic)
  current := complexCurl magnetic +
    (-Complex.I * (omega : ℂ)) •
      constitutiveDisplacementField epsilon xi electric magnetic
  electric_regular := electric_regular
  magnetic_regular := magnetic_regular
  magnetic_curl_regular := magnetic_curl_regular
  displacement_regular := displacement_regular
  induction_regular := induction_regular
  displacement_eq := by intro x; rfl
  induction_eq := by intro x; rfl
  faraday := by intro x; exact hfaraday x
  ampere := by
    intro x
    simp only [Pi.add_apply]
    simp only [Pi.smul_apply]
    abel_nf
  gauss_electric := by intro x; rfl
  gauss_magnetic := by intro x; exact hgaussMagnetic x

/-- The nonzero-frequency constructor needs only Faraday compatibility:
magnetic Gauss is derived by `gauss_magnetic_of_faraday` from the explicit
regularity assumptions. -/
def ofManufacturedSources_of_nonzero_frequency
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x) :
    PhyslibSmoothBianisotropicSystem :=
  ofManufacturedSources omega epsilon mu xi zeta electric magnetic
    electric_regular magnetic_regular magnetic_curl_regular
    displacement_regular induction_regular hfaraday
    (gauss_magnetic_of_faraday omega electric
      (constitutiveInductionField mu zeta electric magnetic)
      electric_regular induction_regular homega hfaraday)

@[simp]
theorem ofManufacturedSources_of_nonzero_frequency_omega
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x) :
    (ofManufacturedSources_of_nonzero_frequency omega epsilon mu xi zeta
      electric magnetic electric_regular magnetic_regular
      magnetic_curl_regular displacement_regular induction_regular homega
      hfaraday).omega = omega := rfl

/-! ## Source-free arbitrary-medium systems -/

/-- Construct a source-free Maxwell system for arbitrary spatially varying
bianisotropic coefficients.  The displacement and induction are the
constitutive fields, while the two curl and two divergence equations are
supplied explicitly.  No coefficient regularity or PDE existence claim is
hidden in this constructor. -/
def ofSourceFree
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x)
    (hampere : ∀ x, complexCurl magnetic x =
      (0 : ComplexSpatialVector) - (-Complex.I * (omega : ℂ)) •
        constitutiveDisplacementField epsilon xi electric magnetic x)
    (hgaussElectric : ∀ x, complexDiv
      (constitutiveDisplacementField epsilon xi electric magnetic) x = 0)
    (hgaussMagnetic : ∀ x, complexDiv
      (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    PhyslibSmoothBianisotropicSystem where
  omega := omega
  epsilon := epsilon
  mu := mu
  xi := xi
  zeta := zeta
  electric := electric
  magnetic := magnetic
  displacement := constitutiveDisplacementField epsilon xi electric magnetic
  induction := constitutiveInductionField mu zeta electric magnetic
  charge := fun _ => 0
  current := 0
  electric_regular := electric_regular
  magnetic_regular := magnetic_regular
  magnetic_curl_regular := magnetic_curl_regular
  displacement_regular := displacement_regular
  induction_regular := induction_regular
  displacement_eq := by intro x; rfl
  induction_eq := by intro x; rfl
  faraday := by intro x; exact hfaraday x
  ampere := by intro x; exact hampere x
  gauss_electric := by intro x; simpa using hgaussElectric x
  gauss_magnetic := by intro x; exact hgaussMagnetic x

/-- The nonzero-frequency source-free constructor derives magnetic Gauss from
Faraday and the concrete Physlib identity `div (curl E) = 0`. -/
def ofSourceFree_of_nonzero_frequency
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x)
    (hampere : ∀ x, complexCurl magnetic x =
      (0 : ComplexSpatialVector) - (-Complex.I * (omega : ℂ)) •
        constitutiveDisplacementField epsilon xi electric magnetic x)
    (hgaussElectric : ∀ x, complexDiv
      (constitutiveDisplacementField epsilon xi electric magnetic) x = 0) :
    PhyslibSmoothBianisotropicSystem :=
  ofSourceFree omega epsilon mu xi zeta electric magnetic
    electric_regular magnetic_regular magnetic_curl_regular
    displacement_regular induction_regular hfaraday hampere hgaussElectric
    (gauss_magnetic_of_faraday omega electric
      (constitutiveInductionField mu zeta electric magnetic)
      electric_regular induction_regular homega hfaraday)

/-! ## Source canonicality -/

/-- Once frequency, magnetic field, and displacement are fixed, Ampere's law
uniquely determines the impressed current.  This is the regularity-indexed
counterpart of the abstract spatial source theorem. -/
theorem current_eq_manufacturedCurrent
    (system : PhyslibSmoothBianisotropicSystem) :
    system.current =
      complexCurl system.magnetic +
        (-Complex.I * (system.omega : ℂ)) • system.displacement := by
  funext x
  calc
    system.current x =
        (system.current x - (-Complex.I * (system.omega : ℂ)) • system.displacement x) +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by abel
    _ = complexCurl system.magnetic x +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by
      rw [← system.ampere x]

/-- Once displacement and the concrete divergence are fixed, Gauss's law
uniquely determines the charge field. -/
theorem charge_eq_manufacturedCharge
    (system : PhyslibSmoothBianisotropicSystem) :
    system.charge = complexDiv system.displacement := by
  funext x
  exact (system.gauss_electric x).symm

/-- Two regular Physlib systems with the same frequency, magnetic field, and
 displacement have the same canonical source fields. -/
theorem sources_unique_of_same_fields
    (system₁ system₂ : PhyslibSmoothBianisotropicSystem)
    (homega : system₁.omega = system₂.omega)
    (hmagnetic : system₁.magnetic = system₂.magnetic)
    (hdisplacement : system₁.displacement = system₂.displacement) :
    system₁.charge = system₂.charge ∧
      system₁.current = system₂.current := by
  constructor
  · calc
      system₁.charge = complexDiv system₁.displacement :=
        charge_eq_manufacturedCharge system₁
      _ = complexDiv system₂.displacement := by rw [hdisplacement]
      _ = system₂.charge := (charge_eq_manufacturedCharge system₂).symm
  · calc
      system₁.current = complexCurl system₁.magnetic +
          (-Complex.I * (system₁.omega : ℂ)) • system₁.displacement :=
        current_eq_manufacturedCurrent system₁
      _ = complexCurl system₂.magnetic +
          (-Complex.I * (system₂.omega : ℂ)) • system₂.displacement := by
        rw [hmagnetic, homega, hdisplacement]
      _ = system₂.current := (current_eq_manufacturedCurrent system₂).symm

@[simp]
theorem ofManufacturedSources_omega
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (displacement_regular : ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic))
    (induction_regular : ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic))
    (hfaraday :
      ∀ x, complexCurl electric x =
        (-Complex.I * (omega : ℂ)) •
          constitutiveInductionField mu zeta electric magnetic x)
    (hgaussMagnetic :
      ∀ x, complexDiv
        (constitutiveInductionField mu zeta electric magnetic) x = 0) :
    (ofManufacturedSources omega epsilon mu xi zeta electric magnetic
      electric_regular magnetic_regular magnetic_curl_regular
      displacement_regular induction_regular hfaraday hgaussMagnetic).omega =
      omega := rfl

def SourceFree (system : PhyslibSmoothBianisotropicSystem) : Prop :=
  (∀ x, system.charge x = 0) ∧ (∀ x, system.current x = 0)


/-- Source freedom is equivalent to vanishing of the two concrete residuals:
Gauss for displacement and Ampere with zero impressed current. -/
theorem sourceFree_iff_residuals
    (system : PhyslibSmoothBianisotropicSystem) :
    system.SourceFree ↔
      (∀ x, complexDiv system.displacement x = 0) ∧
      (∀ x, complexCurl system.magnetic x =
        (0 : ComplexSpatialVector) -
          (-Complex.I * (system.omega : ℂ)) • system.displacement x) := by
  constructor
  · intro hsource
    refine ⟨?_, ?_⟩
    · intro x
      calc
        complexDiv system.displacement x = system.charge x :=
          system.gauss_electric x
        _ = 0 := hsource.1 x
    · intro x
      simpa [hsource.2 x] using system.ampere x
  · rintro ⟨hdiv, hcurl⟩
    refine ⟨?_, ?_⟩
    · intro x
      rw [← system.gauss_electric x]
      exact hdiv x
    · intro x
      calc
        system.current x =
            (system.current x - (-Complex.I * (system.omega : ℂ)) • system.displacement x) +
              (-Complex.I * (system.omega : ℂ)) • system.displacement x := by abel
        _ = complexCurl system.magnetic x +
              (-Complex.I * (system.omega : ℂ)) • system.displacement x := by
          rw [← system.ampere x]
        _ = ((0 : ComplexSpatialVector) -
              (-Complex.I * (system.omega : ℂ)) • system.displacement x) +
              (-Complex.I * (system.omega : ℂ)) • system.displacement x := by rw [hcurl x]
        _ = 0 := by abel
theorem constitutive_displacement
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    system.displacement x =
      (system.epsilon x).mulVec (system.electric x) +
        (system.xi x).mulVec (system.magnetic x) :=
  system.displacement_eq x

theorem constitutive_induction
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    system.induction x =
      (system.zeta x).mulVec (system.electric x) +
        (system.mu x).mulVec (system.magnetic x) :=
  system.induction_eq x

theorem charge_eq_divergence
    (system : PhyslibSmoothBianisotropicSystem) :
    system.charge = complexDiv system.displacement := by
  funext x
  exact (system.gauss_electric x).symm

theorem current_eq_curl_plus_frequency_displacement
    (system : PhyslibSmoothBianisotropicSystem) :
    system.current =
      complexCurl system.magnetic + (-Complex.I * (system.omega : ℂ)) • system.displacement := by
  funext x
  calc
    system.current x =
        (system.current x - (-Complex.I * (system.omega : ℂ)) • system.displacement x) +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by abel
    _ = complexCurl system.magnetic x +
          (-Complex.I * (system.omega : ℂ)) • system.displacement x := by
      rw [← system.ampere x]

theorem continuity_equation
    (system : PhyslibSmoothBianisotropicSystem) (x : PhyslibSpace) :
    complexDiv system.current x =
      (-Complex.I * (system.omega : ℂ)) * system.charge x := by
  have hcurrent := current_eq_curl_plus_frequency_displacement system
  rw [hcurrent, complexDiv_add_of_contDiff _ _
    system.magnetic_curl_regular
    (ComplexSpatialRegularity.complex_smul (-Complex.I * (system.omega : ℂ))
      system.displacement_regular)]
  rw [complexCurl_divergence_free system.magnetic system.magnetic_regular,
    complexDiv_complex_smul_of_contDiff (-Complex.I * (system.omega : ℂ)) system.displacement
      system.displacement_regular,
    ← charge_eq_divergence system]
  simp only [zero_add, Pi.smul_apply, smul_eq_mul]

theorem derived_gauss_magnetic
    (system : PhyslibSmoothBianisotropicSystem)
    (homega : system.omega ≠ 0) :
    complexDiv system.induction = 0 := by
  have h := complexDiv_complexCurl_of_contDiff
    system.electric system.electric_regular
  rw [show complexCurl system.electric =
      (-Complex.I * (system.omega : ℂ)) • system.induction by
        funext x; exact system.faraday x] at h
  rw [complexDiv_complex_smul_of_contDiff (-Complex.I * (system.omega : ℂ)) system.induction
      system.induction_regular] at h
  have hω : (-Complex.I * (system.omega : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr homega)
  exact funext (fun x => (mul_eq_zero.mp (h x)).resolve_left hω)

theorem sourceFree_continuity
    (system : PhyslibSmoothBianisotropicSystem)
    (hsource : system.SourceFree) :
    complexDiv system.current = 0 := by
  funext x
  rw [continuity_equation system x, hsource.1 x]
  simp

end PhyslibSmoothBianisotropicSystem

end
end MaxwellBridge
end LeanPolar
