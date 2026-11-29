module

public import LeanPolar.Maxwell.SpatialSpecification
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Space.Derivatives.Div
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# A complex spatial-calculus bridge to Physlib

`SpatialMaxwellOperators` is deliberately an abstract PDE contract.  This
file supplies the first concrete calculus backend for the complex spatial
fields used by LeanPolar: the real and imaginary parts are interpreted as
Physlib's real `Space 3` vector fields, and `curl`/`div` are combined
componentwise over `ℂ`.

The important boundary is explicit.  Physlib's identity
`div (curl F) = 0` requires a `ContDiff ℝ 2` hypothesis.  Therefore this file
does not manufacture a total `SpatialMaxwellOperators` instance for arbitrary
raw functions.  Instead it proves the correct regularity-indexed theorem and
provides a small API that a later smooth-field Maxwell structure can use.
This is a genuine calculus backend, but not a PDE existence or solver result.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib

noncomputable section

/-! ## Complexification of Physlib's real spatial calculus -/

abbrev PhyslibSpace := Space 3

abbrev ComplexSpatialField := PhyslibSpace → ComplexSpatialVector

def realPartField (field : ComplexSpatialField) :
    PhyslibSpace → EuclideanSpace ℝ (Fin 3) :=
  fun x => WithLp.toLp 2 (fun i => (field x i).re)

def imagPartField (field : ComplexSpatialField) :
    PhyslibSpace → EuclideanSpace ℝ (Fin 3) :=
  fun x => WithLp.toLp 2 (fun i => (field x i).im)

def complexCurl (field : ComplexSpatialField) : ComplexSpatialField :=
  fun x i =>
    ((Space.curl (realPartField field) x) i : ℂ) +
      Complex.I * ((Space.curl (imagPartField field) x) i : ℂ)

def complexDiv (field : ComplexSpatialField) : PhyslibSpace → ℂ :=
  fun x =>
    (Space.div (realPartField field) x : ℂ) +
      Complex.I * (Space.div (imagPartField field) x : ℂ)

@[simp]
theorem complexCurl_re (field : ComplexSpatialField) (x : PhyslibSpace)
    (i : Fin 3) :
    (complexCurl field x i).re = (Space.curl (realPartField field) x) i := by
  simp [complexCurl]

@[simp]
theorem complexCurl_im (field : ComplexSpatialField) (x : PhyslibSpace)
    (i : Fin 3) :
    (complexCurl field x i).im = (Space.curl (imagPartField field) x) i := by
  simp [complexCurl]

@[simp]
theorem realPartField_complexCurl (field : ComplexSpatialField) :
    realPartField (complexCurl field) = Space.curl (realPartField field) := by
  funext x
  ext i
  exact complexCurl_re field x i

@[simp]
theorem imagPartField_complexCurl (field : ComplexSpatialField) :
    imagPartField (complexCurl field) = Space.curl (imagPartField field) := by
  funext x
  ext i
  exact complexCurl_im field x i

/-! ## Regularity-indexed Maxwell identities -/

structure ComplexSpatialRegularity (field : ComplexSpatialField) : Prop where
  real_contDiff : ContDiff ℝ 2 (realPartField field)
  imag_contDiff : ContDiff ℝ 2 (imagPartField field)

theorem complexDiv_complexCurl_of_contDiff
    (field : ComplexSpatialField)
    (hregular : ComplexSpatialRegularity field)
    (x : PhyslibSpace) :
    complexDiv (complexCurl field) x = 0 := by
  rw [complexDiv, realPartField_complexCurl, imagPartField_complexCurl]
  have hreal := Space.div_of_curl_eq_zero
    (realPartField field) hregular.real_contDiff
  have himag := Space.div_of_curl_eq_zero
    (imagPartField field) hregular.imag_contDiff
  have hreal_x := congrFun hreal x
  have himag_x := congrFun himag x
  simp [hreal_x, himag_x]

theorem complexCurl_divergence_free
    (field : ComplexSpatialField)
    (hregular : ComplexSpatialRegularity field) :
    complexDiv (complexCurl field) = 0 := by
  funext x
  exact complexDiv_complexCurl_of_contDiff field hregular x

/-! ## Constant-field regression and a downstream adapter lemma -/

@[simp]
theorem complexCurl_const (v : ComplexSpatialVector) :
    complexCurl (fun _ : PhyslibSpace => v) = 0 := by
  have hreal :
      Space.curl (realPartField (fun _ : PhyslibSpace => v)) = 0 := by
    change Space.curl
      (fun _ : PhyslibSpace => WithLp.toLp 2 (fun i => (v i).re)) = 0
    exact Space.curl_const
  have himag :
      Space.curl (imagPartField (fun _ : PhyslibSpace => v)) = 0 := by
    change Space.curl
      (fun _ : PhyslibSpace => WithLp.toLp 2 (fun i => (v i).im)) = 0
    exact Space.curl_const
  funext x i
  simp only [complexCurl]
  rw [hreal, himag]
  simp

@[simp]
theorem complexDiv_const (v : ComplexSpatialVector) :
    complexDiv (fun _ : PhyslibSpace => v) = 0 := by
  have hreal :
      Space.div (realPartField (fun _ : PhyslibSpace => v)) = 0 := by
    change Space.div
      (fun _ : PhyslibSpace => WithLp.toLp 2 (fun i => (v i).re)) = 0
    exact Space.div_const
  have himag :
      Space.div (imagPartField (fun _ : PhyslibSpace => v)) = 0 := by
    change Space.div
      (fun _ : PhyslibSpace => WithLp.toLp 2 (fun i => (v i).im)) = 0
    exact Space.div_const
  funext x
  simp only [complexDiv]
  rw [hreal, himag]
  simp

end
end MaxwellBridge
end LeanPolar
