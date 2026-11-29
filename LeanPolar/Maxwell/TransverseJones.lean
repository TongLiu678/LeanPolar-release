module

public import LeanPolar.Maxwell.HarmonicWaveX
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Jones geometry for an arbitrary propagation direction

This module isolates the geometric content of a Jones vector.  A propagation
direction and an oriented transverse frame identify a complex three-component
phasor satisfying the Maxwell transversality constraint with a two-component
Jones vector, and the two conversions are exact inverses.

The Maxwell constraint uses the complex-bilinear extension of the real dot
product: no component is conjugated.  The electric-phasor squared-amplitude
proxy instead uses a Hermitian pairing, which conjugates the first phasor.
This is not a Poynting power or power-flux definition.  The two operations are
kept separate so that they cannot be silently interchanged.

The orientation field fixes the order of the transverse axes by the usual
Mathlib cross product.  The fixed positive-x regression uses the ordered
(positive-y, positive-z) frame and therefore preserves LeanPolar's algebraic
Stokes convention C01 = (S2 - i S3) / 2, or S3 = -2 im(C01).  No laboratory
handedness convention is asserted.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Matrix

open scoped RealInnerProductSpace

noncomputable section

/-- A real Cartesian spatial vector. -/
abbrev RealSpatialVector := Fin 3 → ℝ

/-- A complex Cartesian electric-field phasor. -/
abbrev ComplexSpatialVector := Fin 3 → ℂ

/-- Mathlib's real coordinate dot product, named for the geometric layer. -/
def realDot (u v : RealSpatialVector) : ℝ :=
  u ⬝ᵥ v

/-- Coordinatewise complexification of a real spatial vector. -/
def complexify (u : RealSpatialVector) : ComplexSpatialVector :=
  fun i => (u i : ℂ)

/-- Complex-bilinear dot product.  In particular, this does not conjugate
either input and is the product used by the Maxwell constraint k dot E = 0. -/
def complexBilinearDot (u v : ComplexSpatialVector) : ℂ :=
  ∑ i, u i * v i

/-- Hermitian phasor pairing, conjugating the first input.  This is the pairing
used for the electric-phasor squared-amplitude proxy and is intentionally
distinct from `complexBilinearDot`. -/
def hermitianIntensityInner (u v : ComplexSpatialVector) : ℂ :=
  ∑ i, star (u i) * v i

/-- Squared electric-field amplitude obtained from the Hermitian pairing.

This quantity uses only the electric phasor.  It is not a Poynting power or
power-flux claim: no magnetic field, impedance factor, or time averaging is
part of this definition. -/
def phasorIntensity (E : ComplexSpatialVector) : ℝ :=
  (hermitianIntensityInner E E).re

/-- Hermitian electric-phasor intensity is the sum of component norm squares. -/
@[simp]
theorem phasorIntensity_eq_sum_normSq (E : ComplexSpatialVector) :
    phasorIntensity E = ∑ i, Complex.normSq (E i) := by
  simp [phasorIntensity, hermitianIntensityInner,
    ← Complex.normSq_eq_conj_mul_self]

/-- Hermitian electric-phasor intensity is nonnegative. -/
theorem phasorIntensity_nonneg (E : ComplexSpatialVector) :
    0 ≤ phasorIntensity E := by
  rw [phasorIntensity_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (E i)

@[simp]
theorem complexBilinearDot_complexify (u v : RealSpatialVector) :
    complexBilinearDot (complexify u) (complexify v) =
      (realDot u v : ℂ) := by
  simpa [complexBilinearDot, complexify, realDot, dotProduct,
    Function.comp_def] using
      (RingHom.map_dotProduct Complex.ofRealHom u v).symm

theorem complexBilinearDot_linearCombination
    (u v w : ComplexSpatialVector) (a b : ℂ) :
    complexBilinearDot u (fun i => a * v i + b * w i) =
      a * complexBilinearDot u v + b * complexBilinearDot u w := by
  simp [complexBilinearDot, Fin.sum_univ_three]
  ring

theorem realDot_comm (u v : RealSpatialVector) :
    realDot u v = realDot v u := by
  simpa [realDot] using (dotProduct_comm u v)

/-- Expanding the Hermitian pairing of a complex linear combination of two
real spatial axes exposes exactly their real Gram matrix. -/
theorem hermitianIntensityInner_linearCombination_complexify
    (u v : RealSpatialVector) (a b : ℂ) :
    hermitianIntensityInner
        (fun i => a * complexify u i + b * complexify v i)
        (fun i => a * complexify u i + b * complexify v i) =
      star a * a * (realDot u u : ℂ) +
        star a * b * (realDot u v : ℂ) +
        star b * a * (realDot v u : ℂ) +
        star b * b * (realDot v v : ℂ) := by
  simp [hermitianIntensityInner, complexify, realDot, dotProduct,
    Fin.sum_univ_three, star_add, star_mul]
  ring

/-- An arbitrary unit propagation direction in real Cartesian coordinates. -/
@[ext]
structure PropagationDirection where
  unit : RealSpatialVector
  unit_dot_self : realDot unit unit = 1

/-- A unit propagation direction is nonzero. -/
theorem PropagationDirection.unit_ne_zero (n : PropagationDirection) :
    n.unit ≠ 0 := by
  intro h
  have hunit := n.unit_dot_self
  norm_num [h, realDot] at hunit

namespace PropagationDirection

/-- Adapt a Physlib three-dimensional direction to the coordinate-level
direction used by the transverse Jones bridge. -/
def ofPhyslib (direction : Space.Direction 3) : PropagationDirection where
  unit := fun i => direction.unit i
  unit_dot_self := by
    simpa [realDot, dotProduct, pow_two] using
      Space.direction_unit_sq_sum direction

/-- Adapt a coordinate-level propagation direction to Physlib's
three-dimensional direction structure. -/
def toPhyslib (direction : PropagationDirection) : Space.Direction 3 where
  unit := ⟨direction.unit⟩
  norm := by
    rw [Space.norm_eq]
    have hsum : ∑ i, direction.unit i ^ 2 = 1 := by
      simpa [realDot, dotProduct, pow_two] using direction.unit_dot_self
    rw [hsum]
    norm_num

/-- The coordinate-to-Physlib adapter is a left inverse. -/
@[simp]
theorem ofPhyslib_toPhyslib (direction : PropagationDirection) :
    ofPhyslib direction.toPhyslib = direction := by
  ext i
  rfl

/-- The Physlib-to-coordinate adapter is a left inverse. -/
@[simp]
theorem toPhyslib_ofPhyslib (direction : Space.Direction 3) :
    (ofPhyslib direction).toPhyslib = direction := by
  rcases direction with ⟨⟨unit⟩, hunit⟩
  rfl

end PropagationDirection

/-- The Maxwell transversality constraint.  It is complex-bilinear, not
Hermitian: a real direction is complexified and dotted with the phasor without
conjugation. -/
def MaxwellTransverse (n : PropagationDirection)
    (E : ComplexSpatialVector) : Prop :=
  complexBilinearDot (complexify n.unit) E = 0

/-- Complex reconstruction in an ordered real three-frame. -/
def reconstructInFrame (e1 e2 n : RealSpatialVector)
    (E : ComplexSpatialVector) : ComplexSpatialVector :=
  fun i =>
    complexBilinearDot (complexify e1) E * complexify e1 i +
      complexBilinearDot (complexify e2) E * complexify e2 i +
      complexBilinearDot (complexify n) E * complexify n i

/-- Reconstruction is complex-linear in the input phasor. -/
theorem reconstructInFrame_linearCombination
    (e1 e2 n : RealSpatialVector) (E F : ComplexSpatialVector) (a b : ℂ) :
    reconstructInFrame e1 e2 n (fun i => a * E i + b * F i) =
      fun i => a * reconstructInFrame e1 e2 n E i +
        b * reconstructInFrame e1 e2 n F i := by
  funext i
  simp only [reconstructInFrame]
  rw [complexBilinearDot_linearCombination,
    complexBilinearDot_linearCombination,
    complexBilinearDot_linearCombination]
  ring

/-- An ordered, oriented orthonormal transverse frame.

Completeness is derived below from these orthonormality laws by constructing
Mathlib's genuine `OrthonormalBasis`; it is not an extra frame assumption. -/
structure OrientedTransverseFrame (n : PropagationDirection) where
  e1 : RealSpatialVector
  e2 : RealSpatialVector
  e1_dot_self : realDot e1 e1 = 1
  e2_dot_self : realDot e2 e2 = 1
  n_dot_e1 : realDot n.unit e1 = 0
  n_dot_e2 : realDot n.unit e2 = 0
  e1_dot_e2 : realDot e1 e2 = 0
  orientation : crossProduct e1 e2 = n.unit

namespace OrientedTransverseFrame

/-- The frame axes, bundled in Mathlib's Euclidean inner-product space. -/
def euclideanAxes {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) :
    Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 frame.e1, WithLp.toLp 2 frame.e2,
    WithLp.toLp 2 n.unit]

/-- The geometric frame laws make `(e1, e2, n)` an orthonormal family. -/
theorem orthonormal_euclideanAxes {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) :
    Orthonormal ℝ (euclideanAxes frame) := by
  have he1_n : realDot frame.e1 n.unit = 0 := by
    rw [realDot_comm]
    exact frame.n_dot_e1
  have he2_n : realDot frame.e2 n.unit = 0 := by
    rw [realDot_comm]
    exact frame.n_dot_e2
  have he2_e1 : realDot frame.e2 frame.e1 = 0 := by
    rw [realDot_comm]
    exact frame.e1_dot_e2
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · change realDot frame.e1 frame.e1 = 1
    exact frame.e1_dot_self
  · change realDot frame.e2 frame.e1 = 0
    exact he2_e1
  · change realDot n.unit frame.e1 = 0
    exact frame.n_dot_e1
  · change realDot frame.e1 frame.e2 = 0
    exact frame.e1_dot_e2
  · change realDot frame.e2 frame.e2 = 1
    exact frame.e2_dot_self
  · change realDot n.unit frame.e2 = 0
    exact frame.n_dot_e2
  · change realDot frame.e1 n.unit = 0
    exact he1_n
  · change realDot frame.e2 n.unit = 0
    exact he2_n
  · change realDot n.unit n.unit = 1
    exact n.unit_dot_self

/-- A genuine Mathlib orthonormal basis derived from the frame laws. -/
noncomputable def orthonormalBasis {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  let axes := euclideanAxes frame
  let haxes := orthonormal_euclideanAxes frame
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfOrthonormalOfCardEqFinrank haxes (by simp)
  b.toOrthonormalBasis (by simpa [b] using haxes)

@[simp]
theorem orthonormalBasis_apply {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (i : Fin 3) :
    frame.orthonormalBasis i = euclideanAxes frame i := by
  simp [orthonormalBasis]

/-- Real basis decomposition derived from `OrthonormalBasis.sum_repr'`. -/
theorem reconstructRealInFrame_eq {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (x : RealSpatialVector) :
    (fun i =>
      realDot frame.e1 x * frame.e1 i +
        realDot frame.e2 x * frame.e2 i +
        realDot n.unit x * n.unit i) = x := by
  have hs := frame.orthonormalBasis.sum_repr' (WithLp.toLp 2 x)
  have hs' := congrArg
    (fun y : EuclideanSpace ℝ (Fin 3) => WithLp.ofLp y) hs
  funext i
  have hi := congrFun hs' i
  simpa [Fin.sum_univ_three, orthonormalBasis_apply, euclideanAxes,
    EuclideanSpace.inner_toLp_toLp, realDot, dotProduct_comm,
    WithLp.ofLp_toLp, Pi.smul_apply, Pi.add_apply, add_assoc] using hi

/-- Frame reconstruction fixes every complexified real vector. -/
theorem reconstructInFrame_complexify_eq {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (x : RealSpatialVector) :
    reconstructInFrame frame.e1 frame.e2 n.unit (complexify x) =
      complexify x := by
  funext i
  simpa [reconstructInFrame, complexify] using
    congrArg (fun r : ℝ => (r : ℂ))
      (congrFun (frame.reconstructRealInFrame_eq x) i)

/-- Complex three-dimensional basis decomposition, derived from the real
orthonormal-basis theorem rather than stored as a frame field. -/
theorem reconstructInFrame_eq {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (E : ComplexSpatialVector) :
    reconstructInFrame frame.e1 frame.e2 n.unit E = E := by
  let Er : RealSpatialVector := fun i => (E i).re
  let Ei : RealSpatialVector := fun i => (E i).im
  have hsplit :
      (fun i => (1 : ℂ) * complexify Er i +
        Complex.I * complexify Ei i) = E := by
    funext i
    simpa [Er, Ei, complexify, mul_comm] using Complex.re_add_im (E i)
  calc
    reconstructInFrame frame.e1 frame.e2 n.unit E =
        reconstructInFrame frame.e1 frame.e2 n.unit
          (fun i => (1 : ℂ) * complexify Er i +
            Complex.I * complexify Ei i) :=
      congrArg (reconstructInFrame frame.e1 frame.e2 n.unit) hsplit.symm
    _ = fun i =>
        (1 : ℂ) * reconstructInFrame frame.e1 frame.e2 n.unit
          (complexify Er) i +
        Complex.I * reconstructInFrame frame.e1 frame.e2 n.unit
          (complexify Ei) i :=
      reconstructInFrame_linearCombination frame.e1 frame.e2 n.unit
        (complexify Er) (complexify Ei) 1 Complex.I
    _ = fun i => (1 : ℂ) * complexify Er i +
        Complex.I * complexify Ei i := by
      rw [frame.reconstructInFrame_complexify_eq Er,
        frame.reconstructInFrame_complexify_eq Ei]
    _ = E := hsplit

end OrientedTransverseFrame

/-- Every unit propagation direction admits an oriented transverse frame.

The construction is noncomputable because Mathlib classically extends the
normal to an orthonormal basis. It then sets `e2 = n × e1`, so the requested
orientation is proved without changing the supplied normal. -/
theorem exists_orientedTransverseFrame (n : PropagationDirection) :
    Nonempty (OrientedTransverseFrame n) := by
  let nE : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 n.unit
  let s : Set (Fin 3) := {2}
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ => nE
  have hv : Orthonormal ℝ (s.restrict v) := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin 3) = 2 := by
      have hi' := i.property
      change (i : Fin 3) = 2 at hi'
      exact hi'
    have hj : (j : Fin 3) = 2 := by
      have hj' := j.property
      change (j : Fin 3) = 2 at hj'
      exact hj'
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst j
    simp only [if_pos rfl]
    change realDot n.unit n.unit = 1
    exact n.unit_dot_self
  obtain ⟨b, hb⟩ :=
    hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb2 : b 2 = nE := hb 2 (by simp [s])
  let e1 : RealSpatialVector := WithLp.ofLp (b 0)
  have he1_self : realDot e1 e1 = 1 := by
    have h := b.inner_eq_one (0 : Fin 3)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial] at h
    change realDot e1 e1 = 1 at h
    exact h
  have hn_e1 : realDot n.unit e1 = 0 := by
    have h := b.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide)
    rw [hb2] at h
    simpa [realDot, e1, nE, EuclideanSpace.inner_eq_star_dotProduct] using h
  let e2 : RealSpatialVector := crossProduct n.unit e1
  have hn_e2 : realDot n.unit e2 = 0 := by
    simpa [realDot, e2] using dot_self_cross n.unit e1
  have he1_e2 : realDot e1 e2 = 0 := by
    simpa [realDot, e2] using dot_cross_self n.unit e1
  have he2_self : realDot e2 e2 = 1 := by
    change crossProduct n.unit e1 ⬝ᵥ crossProduct n.unit e1 = 1
    rw [cross_dot_cross]
    change realDot n.unit n.unit * realDot e1 e1 -
      realDot n.unit e1 * realDot e1 n.unit = 1
    rw [n.unit_dot_self, he1_self, hn_e1]
    ring
  have horient : crossProduct e1 e2 = n.unit := by
    calc
      crossProduct e1 e2 =
          crossProduct e1 (crossProduct n.unit e1) := rfl
      _ = (e1 ⬝ᵥ e1) • n.unit - (n.unit ⬝ᵥ e1) • e1 :=
        cross_cross_eq_smul_sub_smul' e1 n.unit e1
      _ = n.unit := by
        change realDot e1 e1 • n.unit - realDot n.unit e1 • e1 = n.unit
        rw [he1_self, hn_e1]
        simp
  exact ⟨{
    e1 := e1
    e2 := e2
    e1_dot_self := he1_self
    e2_dot_self := he2_self
    n_dot_e1 := hn_e1
    n_dot_e2 := hn_e2
    e1_dot_e2 := he1_e2
    orientation := horient
  }⟩

/-- A complex electric phasor satisfying the Maxwell complex-bilinear
transversality constraint for `n`. -/
@[ext]
structure TransversePhasor (n : PropagationDirection) where
  field : ComplexSpatialVector
  transverse : MaxwellTransverse n field

namespace OrientedTransverseFrame

/-- Extract Jones coordinates in the ordered transverse frame. -/
def toJones {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (E : TransversePhasor n) : JonesVec :=
  ![complexBilinearDot (complexify frame.e1) E.field,
    complexBilinearDot (complexify frame.e2) E.field]

/-- Reconstruct the transverse phasor represented by a Jones vector. -/
def ofJones {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (psi : JonesVec) : TransversePhasor n where
  field := fun i =>
    psi 0 * complexify frame.e1 i + psi 1 * complexify frame.e2 i
  transverse := by
    change complexBilinearDot (complexify n.unit)
      (fun i =>
        psi 0 * complexify frame.e1 i +
          psi 1 * complexify frame.e2 i) = 0
    rw [complexBilinearDot_linearCombination]
    simp [frame.n_dot_e1, frame.n_dot_e2]

/-- In an orthonormal transverse frame, the Hermitian pairing of a
reconstructed electric phasor is the Jones component norm-square sum. -/
theorem hermitianIntensityInner_ofJones {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (psi : JonesVec) :
    hermitianIntensityInner (frame.ofJones psi).field
        (frame.ofJones psi).field =
      star (psi 0) * psi 0 + star (psi 1) * psi 1 := by
  have he2e1 : realDot frame.e2 frame.e1 = 0 := by
    rw [realDot_comm]
    exact frame.e1_dot_e2
  simpa [OrientedTransverseFrame.ofJones, frame.e1_dot_self,
    frame.e2_dot_self, frame.e1_dot_e2, he2e1] using
    hermitianIntensityInner_linearCombination_complexify
      frame.e1 frame.e2 (psi 0) (psi 1)

/-- Reconstructing Jones coordinates in a chosen oriented transverse frame
preserves Hermitian electric-phasor intensity.  This is a squared electric
amplitude equality, not a Poynting power or power-flux theorem. -/
@[simp]
theorem phasorIntensity_ofJones {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (psi : JonesVec) :
    phasorIntensity (frame.ofJones psi).field = psi.intensity := by
  unfold phasorIntensity
  rw [frame.hermitianIntensityInner_ofJones]
  simp [JonesVec.intensity,
    ← Complex.normSq_eq_conj_mul_self]

/-- Jones extraction is a left inverse of frame reconstruction. -/
@[simp]
theorem toJones_ofJones {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (psi : JonesVec) :
    frame.toJones (frame.ofJones psi) = psi := by
  funext i
  fin_cases i
  · change
      complexBilinearDot (complexify frame.e1)
          (fun j =>
            psi 0 * complexify frame.e1 j +
              psi 1 * complexify frame.e2 j) =
        psi 0
    rw [complexBilinearDot_linearCombination]
    simp [frame.e1_dot_self, frame.e1_dot_e2]
  · have he2e1 : realDot frame.e2 frame.e1 = 0 := by
      rw [realDot_comm]
      exact frame.e1_dot_e2
    change
      complexBilinearDot (complexify frame.e2)
          (fun j =>
            psi 0 * complexify frame.e1 j +
              psi 1 * complexify frame.e2 j) =
        psi 1
    rw [complexBilinearDot_linearCombination]
    simp [he2e1, frame.e2_dot_self]

/-- Frame reconstruction is a left inverse of Jones extraction on Maxwell
transverse phasors. -/
@[simp]
theorem ofJones_toJones {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (E : TransversePhasor n) :
    frame.ofJones (frame.toJones E) = E := by
  apply TransversePhasor.ext
  change
    (fun i =>
      complexBilinearDot (complexify frame.e1) E.field *
          complexify frame.e1 i +
        complexBilinearDot (complexify frame.e2) E.field *
          complexify frame.e2 i) =
      E.field
  have htransverse :
      complexBilinearDot (complexify n.unit) E.field = 0 := E.transverse
  have hcomplete := frame.reconstructInFrame_eq E.field
  change
    (fun i =>
      complexBilinearDot (complexify frame.e1) E.field *
          complexify frame.e1 i +
        complexBilinearDot (complexify frame.e2) E.field *
          complexify frame.e2 i +
        complexBilinearDot (complexify n.unit) E.field *
          complexify n.unit i) =
      E.field at hcomplete
  rw [htransverse] at hcomplete
  funext i
  simpa using congrFun hcomplete i

/-- Extracting Jones coordinates in a chosen oriented transverse frame
preserves Hermitian electric-phasor intensity.  This is the reverse direction
of `phasorIntensity_ofJones`. -/
@[simp]
theorem toJones_intensity {n : PropagationDirection}
    (frame : OrientedTransverseFrame n) (E : TransversePhasor n) :
    (frame.toJones E).intensity = phasorIntensity E.field := by
  calc
    (frame.toJones E).intensity =
        phasorIntensity (frame.ofJones (frame.toJones E)).field :=
      (frame.phasorIntensity_ofJones (frame.toJones E)).symm
    _ = phasorIntensity E.field := by rw [frame.ofJones_toJones]

/-- Change Jones coordinates from `source` to `target` while representing the
same transverse electric phasor.  Both frames have the same propagation
direction; no global or continuous choice of frames is made. -/
def changeCoordinates {n : PropagationDirection}
    (source target : OrientedTransverseFrame n) (psi : JonesVec) : JonesVec :=
  target.toJones (source.ofJones psi)

/-- Coordinate change reconstructs exactly the source-frame phasor. -/
@[simp]
theorem ofJones_changeCoordinates {n : PropagationDirection}
    (source target : OrientedTransverseFrame n) (psi : JonesVec) :
    target.ofJones (changeCoordinates source target psi) =
      source.ofJones psi := by
  simp [changeCoordinates]

/-- Changing coordinates of a phasor already extracted from `source` is the
same as extracting it directly in `target`. -/
@[simp]
theorem changeCoordinates_toJones {n : PropagationDirection}
    (source target : OrientedTransverseFrame n) (E : TransversePhasor n) :
    changeCoordinates source target (source.toJones E) = target.toJones E := by
  simp [changeCoordinates]

/-- Coordinate change through an intermediate oriented frame composes. -/
@[simp]
theorem changeCoordinates_trans {n : PropagationDirection}
    (source middle target : OrientedTransverseFrame n) (psi : JonesVec) :
    changeCoordinates middle target
        (changeCoordinates source middle psi) =
      changeCoordinates source target psi := by
  simp [changeCoordinates]

/-- Changing to another oriented frame and back recovers the original Jones
coordinates. -/
@[simp]
theorem changeCoordinates_symm {n : PropagationDirection}
    (source target : OrientedTransverseFrame n) (psi : JonesVec) :
    changeCoordinates target source
        (changeCoordinates source target psi) = psi := by
  simp [changeCoordinates]

/-- Jones intensity is independent of the chosen oriented transverse frame
for a fixed propagation direction. -/
@[simp]
theorem changeCoordinates_intensity {n : PropagationDirection}
    (source target : OrientedTransverseFrame n) (psi : JonesVec) :
    (changeCoordinates source target psi).intensity = psi.intensity := by
  calc
    (changeCoordinates source target psi).intensity =
        phasorIntensity
          (target.ofJones (changeCoordinates source target psi)).field :=
      (target.phasorIntensity_ofJones
        (changeCoordinates source target psi)).symm
    _ = phasorIntensity (source.ofJones psi).field := by
      rw [ofJones_changeCoordinates]
    _ = psi.intensity := source.phasorIntensity_ofJones psi

end OrientedTransverseFrame

/-- Positive Cartesian x axis. -/
def positiveXAxis : RealSpatialVector := ![1, 0, 0]

/-- Positive Cartesian y axis. -/
def positiveYAxis : RealSpatialVector := ![0, 1, 0]

/-- Positive Cartesian z axis. -/
def positiveZAxis : RealSpatialVector := ![0, 0, 1]

/-- Positive-x propagation direction used by the fixed-direction bridge. -/
def positiveXPropagation : PropagationDirection where
  unit := positiveXAxis
  unit_dot_self := by
    norm_num [realDot, positiveXAxis, vec3_dotProduct']

/-- The ordered (positive-y, positive-z) frame transverse to positive x. -/
def positiveXFrame : OrientedTransverseFrame positiveXPropagation where
  e1 := positiveYAxis
  e2 := positiveZAxis
  e1_dot_self := by
    norm_num [realDot, positiveYAxis, vec3_dotProduct']
  e2_dot_self := by
    norm_num [realDot, positiveZAxis, vec3_dotProduct']
  n_dot_e1 := by
    norm_num [realDot, positiveXPropagation, positiveXAxis, positiveYAxis,
      vec3_dotProduct']
  n_dot_e2 := by
    norm_num [realDot, positiveXPropagation, positiveXAxis, positiveZAxis,
      vec3_dotProduct']
  e1_dot_e2 := by
    norm_num [realDot, positiveYAxis, positiveZAxis, vec3_dotProduct']
  orientation := by
    rw [cross_apply]
    funext i
    fin_cases i <;>
      simp [positiveXPropagation, positiveXAxis, positiveYAxis,
        positiveZAxis]

/-- The new positive-x direction has the same coordinate unit vector as the
existing Physlib-backed fixed-direction adapter. -/
theorem positiveXPropagation_unit_eq_positiveXDirection :
    positiveXPropagation.unit =
      fun i => positiveXDirection.unit i := by
  funext i
  fin_cases i <;>
    simp [positiveXPropagation, positiveXAxis, positiveXDirection,
      Space.basis_apply]

/-- Explicit positive-x transverse phasor with ordered y/z Jones components. -/
def positiveXPhasor (psi : JonesVec) :
    TransversePhasor positiveXPropagation where
  field := ![0, psi 0, psi 1]
  transverse := by
    simp [MaxwellTransverse, complexBilinearDot, complexify,
      positiveXPropagation, positiveXAxis, Fin.sum_univ_three]

/-- The standard y/z frame extracts exactly the supplied Jones vector. -/
@[simp]
theorem positiveXFrame_toJones_positiveXPhasor (psi : JonesVec) :
    positiveXFrame.toJones (positiveXPhasor psi) = psi := by
  funext i
  fin_cases i <;>
    simp [OrientedTransverseFrame.toJones, positiveXFrame, positiveXPhasor,
      complexBilinearDot, complexify, positiveYAxis, positiveZAxis,
      Fin.sum_univ_three]

/-- Complex phasor underlying Physlib's existing positive-x harmonic family. -/
noncomputable def harmonicWaveXPhasor (E0 phase : Fin 2 → ℝ) :
    TransversePhasor positiveXPropagation :=
  positiveXPhasor (JonesVec.ofAmplitudePhase E0 phase)

/-- Extracting the y/z coordinates of the fixed-x harmonic phasor recovers its
existing Jones components definitionally. -/
@[simp]
theorem positiveXFrame_toJones_harmonicWaveXPhasor
    (E0 phase : Fin 2 → ℝ) :
    positiveXFrame.toJones (harmonicWaveXPhasor E0 phase) =
      JonesVec.ofAmplitudePhase E0 phase :=
  positiveXFrame_toJones_positiveXPhasor _

/-- Regression bridge: the existing Physlib harmonic-wave transverse electric
field uses precisely the Jones coordinates extracted by the standard y/z
frame. -/
theorem harmonicWaveX_transverse_eq_re_carrier_mul_frameJones
    (freeSpace : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E0 phase : Fin 2 → ℝ) (t : Time) (x : Space 3) (i : Fin 2) :
    Electromagnetism.ElectromagneticPotential.electricField freeSpace.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX
        freeSpace k E0 phase) t x i.succ =
      Complex.re
        (carrier freeSpace k t x *
          positiveXFrame.toJones (harmonicWaveXPhasor E0 phase) i) := by
  rw [positiveXFrame_toJones_harmonicWaveXPhasor]
  exact harmonicWaveX_transverse_eq_re_carrier_mul_jones
    freeSpace k hk E0 phase t x i

end

end MaxwellBridge
end LeanPolar
