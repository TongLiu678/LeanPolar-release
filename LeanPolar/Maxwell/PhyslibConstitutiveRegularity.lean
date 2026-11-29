module

public import LeanPolar.Maxwell.PhyslibSmoothMaxwell
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Constitutive regularity for the Physlib Maxwell bridge

This module closes the first regularity gap in the smooth arbitrary-medium
layer.  It gives a componentwise `ContDiff` contract for spatially varying
complex constitutive tensors and proves that the constitutive action preserves
the complex spatial regularity used by the Physlib curl/divergence backend.

The result is deliberately a regularity theorem, not a PDE existence theorem:
the coefficient and field regularity hypotheses are explicit inputs.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-- Componentwise real/imaginary regularity for a spatially varying complex
constitutive tensor.  This is the coefficient-side companion to
`ComplexSpatialRegularity`. -/
structure ConstitutiveTensorRegularity
    (tensorField : PhyslibSpace → ConstitutiveTensor) : Prop where
  real_contDiff : ∀ i j, ContDiff ℝ 2 (fun x => (tensorField x i j).re)
  imag_contDiff : ∀ i j, ContDiff ℝ 2 (fun x => (tensorField x i j).im)

namespace ConstitutiveTensorRegularity

theorem const (tensor : ConstitutiveTensor) :
    ConstitutiveTensorRegularity (fun _ : PhyslibSpace => tensor) := by
  constructor <;> intro i j <;> exact contDiff_const

end ConstitutiveTensorRegularity

namespace ComplexSpatialRegularity

theorem real_component
    {field : ComplexSpatialField} (hfield : ComplexSpatialRegularity field)
    (j : Fin 3) : ContDiff ℝ 2 (fun x => (field x j).re) := by
  have hcomponent :=
    (contDiff_piLp (2 : ENNReal)).mp hfield.real_contDiff j
  simpa [realPartField] using hcomponent

theorem imag_component
    {field : ComplexSpatialField} (hfield : ComplexSpatialRegularity field)
    (j : Fin 3) : ContDiff ℝ 2 (fun x => (field x j).im) := by
  have hcomponent :=
    (contDiff_piLp (2 : ENNReal)).mp hfield.imag_contDiff j
  simpa [imagPartField] using hcomponent

end ComplexSpatialRegularity

/-! ## Derivative-order bookkeeping for curls -/

/-
ComplexSpatialRegularity is the order-two contract required by Physlib's
div (curl ·) = 0 theorem.  A Maxwell field is often specified one order
above that contract: a C^3 field has a C^2 curl.  Keeping the order-indexed
wrapper here lets downstream constructors derive, rather than separately
assume, the regularity of a curl.
-/
structure ComplexSpatialRegularityN (order : ℕ) (field : ComplexSpatialField) : Prop where
  real_contDiff : ContDiff ℝ order (realPartField field)
  imag_contDiff : ContDiff ℝ order (imagPartField field)

theorem ComplexSpatialRegularityN.to_order_two
    {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularityN 3 field) :
    ComplexSpatialRegularity field := by
  constructor
  · exact hfield.real_contDiff.of_le (by norm_num)
  · exact hfield.imag_contDiff.of_le (by norm_num)


/-
The coordinate form of Space.curl is a finite sum of first derivatives.
The explicit proof is intentionally kept here instead of introducing a
black-box smoothness axiom: the three components are the familiar
partial_2 F_3 - partial_3 F_2, partial_3 F_1 - partial_1 F_3, and
partial_1 F_2 - partial_2 F_1 combinations.
-/
theorem contDiff_curl_of_three
    {part : PhyslibSpace → EuclideanSpace ℝ (Fin 3)}
    (hpart : ContDiff ℝ 3 part) :
    ContDiff ℝ 2 (Space.curl part) := by
  have hcomponent (j k : Fin 3) :
      ContDiff ℝ 2 (fun x => Space.deriv k (fun y => (part y) j) x) := by
    have hbase := (contDiff_piLp (2 : ENNReal)).mp hpart j
    have hcomp3 : ContDiff ℝ ((2 : ℕ∞) + 1)
        (fun x => (part x) j) := by
      norm_num
      exact hbase
    have hall := Space.deriv_contDiff (n := (2 : ℕ∞)) hcomp3
    have hcomp := (contDiff_pi).mp hall k
    exact hcomp
  apply (contDiff_piLp (2 : ENNReal)).mpr
  intro i
  fin_cases i
  · unfold Space.curl
    exact (hcomponent 2 1).sub (hcomponent 1 2)
  · unfold Space.curl
    exact (hcomponent 0 2).sub (hcomponent 2 0)
  · unfold Space.curl
    exact (hcomponent 1 0).sub (hcomponent 0 1)

theorem complexCurl_regular_of_three
    {field : ComplexSpatialField}
    (hfield : ComplexSpatialRegularityN 3 field) :
    ComplexSpatialRegularity (complexCurl field) := by
  constructor
  · rw [realPartField_complexCurl]
    exact contDiff_curl_of_three hfield.real_contDiff
  · rw [imagPartField_complexCurl]
    exact contDiff_curl_of_three hfield.imag_contDiff
/-! ## Regularity of a constitutive matrix action -/

theorem constitutive_mulVec_regular
    (tensorField : PhyslibSpace → ConstitutiveTensor)
    (field : ComplexSpatialField)
    (htensor : ConstitutiveTensorRegularity tensorField)
    (hfield : ComplexSpatialRegularity field) :
    ComplexSpatialRegularity (fun x => (tensorField x).mulVec (field x)) := by
  have hfield_re : ∀ j : Fin 3,
      ContDiff ℝ 2 (fun x => (field x j).re) :=
    fun j => ComplexSpatialRegularity.real_component hfield j
  have hfield_im : ∀ j : Fin 3,
      ContDiff ℝ 2 (fun x => (field x j).im) :=
    fun j => ComplexSpatialRegularity.imag_component hfield j
  constructor
  · apply (contDiff_piLp (2 : ENNReal)).mpr
    intro i
    have h0r := (htensor.real_contDiff i 0).mul (hfield_re 0)
    have h0i := (htensor.imag_contDiff i 0).mul (hfield_im 0)
    have h1r := (htensor.real_contDiff i 1).mul (hfield_re 1)
    have h1i := (htensor.imag_contDiff i 1).mul (hfield_im 1)
    have h2r := (htensor.real_contDiff i 2).mul (hfield_re 2)
    have h2i := (htensor.imag_contDiff i 2).mul (hfield_im 2)
    have hsum :=
      ((h0r.sub h0i).add (h1r.sub h1i)).add (h2r.sub h2i)
    simpa [realPartField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Complex.mul_re, Complex.add_re,
      Complex.sub_re] using hsum
  · apply (contDiff_piLp (2 : ENNReal)).mpr
    intro i
    have h0r := (htensor.real_contDiff i 0).mul (hfield_im 0)
    have h0i := (htensor.imag_contDiff i 0).mul (hfield_re 0)
    have h1r := (htensor.real_contDiff i 1).mul (hfield_im 1)
    have h1i := (htensor.imag_contDiff i 1).mul (hfield_re 1)
    have h2r := (htensor.real_contDiff i 2).mul (hfield_im 2)
    have h2i := (htensor.imag_contDiff i 2).mul (hfield_re 2)
    have hsum :=
      ((h0r.add h0i).add (h1r.add h1i)).add (h2r.add h2i)
    simpa [imagPartField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Complex.mul_im, Complex.add_im,
      Complex.sub_im] using hsum

/-! ## Constitutive closure for the Maxwell fields -/

/-- The electric displacement inherits Physlib spatial regularity from a
regular permittivity/magnetoelectric pair and regular electric/magnetic fields. -/
theorem constitutiveDisplacementField_regular
    (epsilon xi : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hxi : ConstitutiveTensorRegularity xi)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity
      (constitutiveDisplacementField epsilon xi electric magnetic) := by
  change ComplexSpatialRegularity
    (fun x => (epsilon x).mulVec (electric x) +
      (xi x).mulVec (magnetic x))
  exact (constitutive_mulVec_regular epsilon electric hepsilon helectric).add
    (constitutive_mulVec_regular xi magnetic hxi hmagnetic)

/-- The magnetic induction inherits Physlib spatial regularity from a regular
permeability/chiral pair and regular electric/magnetic fields. -/
theorem constitutiveInductionField_regular
    (mu zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hmu : ConstitutiveTensorRegularity mu)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (helectric : ComplexSpatialRegularity electric)
    (hmagnetic : ComplexSpatialRegularity magnetic) :
    ComplexSpatialRegularity
      (constitutiveInductionField mu zeta electric magnetic) := by
  change ComplexSpatialRegularity
    (fun x => (zeta x).mulVec (electric x) +
      (mu x).mulVec (magnetic x))
  exact (constitutive_mulVec_regular zeta electric hzeta helectric).add
    (constitutive_mulVec_regular mu magnetic hmu hmagnetic)

/-! ## Constructors with coefficient-derived regularity -/

/-- Manufactured-source Maxwell construction with displacement and induction
regularity derived from the constitutive coefficients. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_constitutive_regular
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_nonzero_frequency
    omega epsilon mu xi zeta electric magnetic electric_regular magnetic_regular
    magnetic_curl_regular
    (constitutiveDisplacementField_regular epsilon xi electric magnetic
      hepsilon hxi electric_regular magnetic_regular)
    (constitutiveInductionField_regular mu zeta electric magnetic
      hmu hzeta electric_regular magnetic_regular)
    homega hfaraday

/-- Source-free Maxwell construction with coefficient-derived displacement and
induction regularity.  The magnetic Gauss law remains derived from Faraday at
nonzero frequency, while electric Gauss and both curl equations are supplied. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_constitutive_regular
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularity magnetic)
    (magnetic_curl_regular :
      ComplexSpatialRegularity (complexCurl magnetic))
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
  PhyslibSmoothBianisotropicSystem.ofSourceFree_of_nonzero_frequency
    omega epsilon mu xi zeta electric magnetic electric_regular magnetic_regular
    magnetic_curl_regular
    (constitutiveDisplacementField_regular epsilon xi electric magnetic
      hepsilon hxi electric_regular magnetic_regular)
    (constitutiveInductionField_regular mu zeta electric magnetic
      hmu hzeta electric_regular magnetic_regular)
    homega hfaraday hampere hgaussElectric
/-- A C3 magnetic field is enough to derive the curl regularity required by
the sourceful Maxwell constructor. -/
def PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_constitutive_regularC3
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
    (homega : omega ≠ 0)
    (hfaraday : ∀ x, complexCurl electric x =
      (-Complex.I * (omega : ℂ)) •
        constitutiveInductionField mu zeta electric magnetic x) :
    PhyslibSmoothBianisotropicSystem :=
  PhyslibSmoothBianisotropicSystem.ofManufacturedSources_of_constitutive_regular
    omega epsilon mu xi zeta electric magnetic hepsilon hmu hxi hzeta
    electric_regular magnetic_regular.to_order_two
    (complexCurl_regular_of_three magnetic_regular) homega hfaraday

/-- The source-free constructor has the same C3 convenience interface; the
magnetic Gauss equation is still derived from Faraday at nonzero frequency. -/
def PhyslibSmoothBianisotropicSystem.ofSourceFree_of_constitutive_regularC3
    (omega : ℝ)
    (epsilon mu xi zeta : PhyslibSpace → ConstitutiveTensor)
    (electric magnetic : ComplexSpatialField)
    (hepsilon : ConstitutiveTensorRegularity epsilon)
    (hmu : ConstitutiveTensorRegularity mu)
    (hxi : ConstitutiveTensorRegularity xi)
    (hzeta : ConstitutiveTensorRegularity zeta)
    (electric_regular : ComplexSpatialRegularity electric)
    (magnetic_regular : ComplexSpatialRegularityN 3 magnetic)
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
  PhyslibSmoothBianisotropicSystem.ofSourceFree_of_constitutive_regular
    omega epsilon mu xi zeta electric magnetic hepsilon hmu hxi hzeta
    electric_regular magnetic_regular.to_order_two
    (complexCurl_regular_of_three magnetic_regular) homega hfaraday hampere
    hgaussElectric


end
end MaxwellBridge
end LeanPolar
