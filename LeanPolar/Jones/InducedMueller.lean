module

public import LeanPolar.Coherency
public import LeanPolar.Mueller.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

set_option maxHeartbeats 2000000

namespace Coherency

/-- The coordinate extraction `Coherency → Stokes` is real-linear.  It is
defined on arbitrary complex matrices; Hermiticity is only needed when the
map is used as a physical coherency-to-Stokes round trip. -/
noncomputable def toStokesLinear : Coherency →ₗ[ℝ] Stokes where
  toFun := toStokes
  map_add' C D := by
    ext <;> simp [toStokes, Matrix.add_apply, Stokes.coordinates, Equiv.add_def] <;> ring
  map_smul' scale C := by
    ext <;> simp [toStokes, Matrix.smul_apply, Stokes.coordinates, Equiv.smul_def] <;> ring

@[simp]
theorem toStokesLinear_apply (C : Coherency) :
    toStokesLinear C = C.toStokes := rfl

end Coherency

namespace JonesMat

/-- Propagation of a coherency matrix `C` by a `2 × 2` complex Jones matrix `J`. -/
def actCoherency (J : JonesMat) (C : Coherency) : Coherency :=
  J * C * J.conjTranspose

/-- Coherency propagation preserves Hermiticity. -/
theorem actCoherency_isHermitian (J : JonesMat) (C : Coherency) (hC : C.IsHermitian) :
    (actCoherency J C).IsHermitian := by
  simpa [actCoherency] using
    (Matrix.isHermitian_mul_mul_conjTranspose (A := C) J hC)

/-- Positive semidefiniteness is preserved by deterministic Jones propagation.

This is the matrix-level statement behind the physicality preservation of
the induced Stokes action.  It is deliberately stated for arbitrary Jones
matrices, including lossy and singular devices. -/
theorem actCoherency_posSemidef (J : JonesMat) (C : Coherency)
    (hC : C.PosSemidef) : (actCoherency J C).PosSemidef := by
  simpa [actCoherency] using hC.mul_mul_conjTranspose_same J

/-! A global phase is invisible to coherency propagation.  The hypothesis is
written algebraically so this theorem does not depend on a particular
exponential or time-harmonic convention. -/

/-- Multiplying a Jones matrix by a unit-modulus global phase leaves its
coherency action unchanged. -/
theorem actCoherency_globalPhase (phase : ℂ) (J : JonesMat) (C : Coherency)
    (hphase : phase * star phase = 1) :
    actCoherency (phase • J) C = actCoherency J C := by
  rw [actCoherency, Matrix.conjTranspose_smul]
  calc
    (phase • J) * C * (star phase • J.conjTranspose) =
        phase • ((J * C) * (star phase • J.conjTranspose)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul]
    _ = phase • (star phase • ((J * C) * J.conjTranspose)) := by
      rw [Matrix.mul_smul]
    _ = (phase * star phase) • ((J * C) * J.conjTranspose) := by
      rw [smul_smul]
    _ = (J * C) * J.conjTranspose := by
      rw [hphase, one_smul]

/-- Sequential coherency propagation satisfies the composition law:
`actCoherency (J2 * J1) C = actCoherency J2 (actCoherency J1 C)`. -/
theorem actCoherency_mul (J1 J2 : JonesMat) (C : Coherency) :
    actCoherency (J2 * J1) C = actCoherency J2 (actCoherency J1 C) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [actCoherency, Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two] <;>
      ring

/-- The identity Jones matrix acts trivially on coherency matrices. -/
theorem actCoherency_one (C : Coherency) :
    actCoherency 1 C = C := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;>
      simp [actCoherency, Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply]

/-- The action of a Jones matrix on a Stokes vector, extracted from coherency propagation. -/
noncomputable def actStokes (J : JonesMat) (s : Stokes) : Stokes :=
  (actCoherency J s.toCoherency).toStokes

/-- Real-linear Jones action on coherency matrices. -/
noncomputable def actCoherencyLinear (J : JonesMat) : Coherency →ₗ[ℝ] Coherency where
  toFun := actCoherency J
  map_add' C D := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [actCoherency, Matrix.mul_apply, Matrix.conjTranspose, Matrix.add_apply,
        Fin.sum_univ_two];
      ring
  map_smul' scale C := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [actCoherency, Matrix.mul_apply, Matrix.conjTranspose, Matrix.smul_apply,
        Fin.sum_univ_two];
      ring

@[simp]
theorem actCoherencyLinear_apply (J : JonesMat) (C : Coherency) :
    actCoherencyLinear J C = actCoherency J C := rfl

/-- Real-linear Jones action on Stokes states, obtained by composing the
Stokes/coherency coordinate maps with the coherency action. -/
noncomputable def actStokesLinear (J : JonesMat) : Stokes →ₗ[ℝ] Stokes :=
  Coherency.toStokesLinear.comp
    ((actCoherencyLinear J).comp Stokes.toCoherencyLinear)

@[simp]
theorem actStokesLinear_apply (J : JonesMat) (s : Stokes) :
    actStokesLinear J s = actStokes J s := rfl

/-- The identity Jones matrix acts trivially on Stokes vectors. -/
@[simp]
theorem actStokes_one (s : Stokes) : actStokes 1 s = s := by
  simp [actStokes, actCoherency_one, Coherency.toStokes_toCoherency]

/-- The Stokes representation is insensitive to a unit-modulus global phase
on the Jones matrix. -/
theorem actStokes_globalPhase (phase : ℂ) (J : JonesMat) (s : Stokes)
    (hphase : phase * star phase = 1) :
    actStokes (phase • J) s = actStokes J s := by
  change (actCoherency (phase • J) s.toCoherency).toStokes =
    (actCoherency J s.toCoherency).toStokes
  rw [actCoherency_globalPhase phase J s.toCoherency hphase]

/-- Sequential Stokes vector action satisfies the composition law:
`actStokes (J2 * J1) s = actStokes J2 (actStokes J1 s)`. -/
theorem actStokes_mul (J1 J2 : JonesMat) (s : Stokes) :
    actStokes (J2 * J1) s = actStokes J2 (actStokes J1 s) := by
  dsimp [actStokes]
  rw [actCoherency_mul]
  have h_herm : (actCoherency J1 s.toCoherency).IsHermitian :=
    actCoherency_isHermitian J1 s.toCoherency (Stokes.toCoherency_isHermitian s)
  rw [Coherency.toCoherency_toStokes (actCoherency J1 s.toCoherency) h_herm]

/-- Jones propagation preserves the physical Stokes cone. -/
theorem actStokes_physical (J : JonesMat) (s : Stokes) (hs : s.Physical) :
    (actStokes J s).Physical := by
  have hC : s.toCoherency.PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s).2 hs
  have hAct : (actCoherency J s.toCoherency).PosSemidef :=
    actCoherency_posSemidef J s.toCoherency hC
  have hHerm : (actCoherency J s.toCoherency).IsHermitian :=
    actCoherency_isHermitian J s.toCoherency (Stokes.toCoherency_isHermitian s)
  apply (Stokes.toCoherency_posSemidef_iff (actStokes J s)).1
  change ((actCoherency J s.toCoherency).toStokes.toCoherency).PosSemidef
  rw [Coherency.toCoherency_toStokes (actCoherency J s.toCoherency) hHerm]
  exact hAct

end JonesMat

/-- Standard basis vector in Stokes space for coordinate index `j : Fin 4`. -/
def stokesBasis (j : Fin 4) : Stokes :=
  Stokes.coordinates.symm (Pi.single j 1)

/-- Coordinate components of `stokesBasis j`. -/
@[simp]
theorem stokesBasis_coordinates (j : Fin 4) :
    (stokesBasis j).coordinates = Pi.single j 1 := by
  simp [stokesBasis, Equiv.apply_symm_apply]

@[simp]
theorem stokesCoordinatesLinear_apply (s : Stokes) :
    Stokes.coordinatesLinear s = Stokes.coordinates s := rfl

@[simp]
theorem stokesCoordinatesLinear_symm_apply (v : Fin 4 → ℝ) :
    Stokes.coordinatesLinear.symm v = Stokes.coordinates.symm v := rfl

/-- Jones action expressed in the fixed real Stokes coordinate functions. -/
noncomputable def actStokesCoordinatesLinear (J : JonesMat) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  Stokes.coordinatesLinear.toLinearMap.comp
    ((JonesMat.actStokesLinear J).comp Stokes.coordinatesLinear.symm.toLinearMap)

@[simp]
theorem actStokesCoordinatesLinear_apply (J : JonesMat) (v : Fin 4 → ℝ) :
    actStokesCoordinatesLinear J v =
      Stokes.coordinates (JonesMat.actStokes J (Stokes.coordinates.symm v)) := rfl

/-- Real `4 × 4` Mueller matrix induced by a `2 × 2` complex Jones matrix. -/
noncomputable def inducedMueller (J : JonesMat) : MuellerMatrix :=
  LinearMap.toMatrix' (actStokesCoordinatesLinear J)

/-- Action of an induced Mueller matrix matches `JonesMat.actStokes`. -/
theorem inducedMueller_act (J : JonesMat) (s : Stokes) :
    (inducedMueller J).act s = JonesMat.actStokes J s := by
  apply Stokes.coordinates.injective
  simp [MuellerMatrix.act, inducedMueller, actStokesCoordinatesLinear,
    stokesCoordinatesLinear_apply, stokesCoordinatesLinear_symm_apply]

/-- The induced Mueller action inherits Jones-level Stokes physicality. -/
theorem inducedMueller_act_physical (J : JonesMat) (s : Stokes) (hs : s.Physical) :
    (MuellerMatrix.act (inducedMueller J) s).Physical := by
  rw [inducedMueller_act]
  exact JonesMat.actStokes_physical J s hs

namespace MuellerMatrix

/-- Two Mueller matrices are equal if they induce identical actions on all Stokes vectors. -/
theorem ext_act {M1 M2 : MuellerMatrix}
    (h : ∀ s : Stokes, MuellerMatrix.act M1 s = MuellerMatrix.act M2 s) : M1 = M2 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hj := h (stokesBasis j)
  have hcoord := congrArg Stokes.coordinates hj
  simpa [MuellerMatrix.act] using hcoord

/-- Action of a Mueller matrix product distributes over sequential vector actions. -/
theorem act_mul (M1 M2 : MuellerMatrix) (s : Stokes) :
    MuellerMatrix.act (M1 * M2) s = MuellerMatrix.act M1 (MuellerMatrix.act M2 s) := by
  apply Stokes.coordinates.injective
  simp [MuellerMatrix.act, Matrix.mulVec_mulVec]

/-- The identity Mueller matrix acts trivially on Stokes vectors. -/
theorem act_one (s : Stokes) :
    MuellerMatrix.act (1 : MuellerMatrix) s = s := by
  apply Stokes.coordinates.injective
  simp [MuellerMatrix.act]

end MuellerMatrix

/-- The induced Mueller representation is also insensitive to a unit-modulus
global phase on the Jones matrix. -/
theorem inducedMueller_globalPhase (phase : ℂ) (J : JonesMat)
    (hphase : phase * star phase = 1) :
    inducedMueller (phase • J) = inducedMueller J := by
  apply MuellerMatrix.ext_act
  intro s
  rw [inducedMueller_act, inducedMueller_act]
  exact JonesMat.actStokes_globalPhase phase J s hphase

/-- Composition law for induced Mueller matrices:
`inducedMueller (J2 * J1) = inducedMueller J2 * inducedMueller J1`. -/
theorem inducedMueller_mul (J1 J2 : JonesMat) :
    inducedMueller (J2 * J1) = inducedMueller J2 * inducedMueller J1 := by
  apply MuellerMatrix.ext_act
  intro s
  calc
    MuellerMatrix.act (inducedMueller (J2 * J1)) s =
        JonesMat.actStokes (J2 * J1) s := inducedMueller_act (J2 * J1) s
    _ = JonesMat.actStokes J2 (JonesMat.actStokes J1 s) :=
      JonesMat.actStokes_mul J1 J2 s
    _ = MuellerMatrix.act (inducedMueller J2 * inducedMueller J1) s := by
      rw [MuellerMatrix.act_mul, inducedMueller_act, inducedMueller_act]

/-- Identity law for induced Mueller matrices:
`inducedMueller 1 = 1`. -/
theorem inducedMueller_one : inducedMueller 1 = 1 := by
  apply MuellerMatrix.ext_act
  intro s
  calc
    MuellerMatrix.act (inducedMueller 1) s = JonesMat.actStokes 1 s :=
      inducedMueller_act 1 s
    _ = s := JonesMat.actStokes_one s
    _ = MuellerMatrix.act (1 : MuellerMatrix) s :=
      (MuellerMatrix.act_one s).symm

namespace Examples

/-- Fast-axis X quarter-wave plate transforms diagonal linear polarization to
right circular polarization (`S3 = +1`) under LeanPolar's sign convention. -/
example : JonesMat.actStokes !![1, 0; 0, Complex.I] Stokes.diagonal = Stokes.rightCircular := by
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [JonesMat.actStokes, JonesMat.actCoherency, Stokes.toCoherency,
      Coherency.toStokes, Stokes.diagonal, Stokes.rightCircular, Matrix.mul_apply,
      Matrix.conjTranspose, Fin.sum_univ_two]

end Examples

end LeanPolar
