module

public import LeanPolar.Jones.InducedMueller
public import LeanPolar.Stokes.Poincare
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure Jones states

A Jones vector `ψ` determines the single-vector outer-product coherency matrix
`ψ ψ†`.  This module connects that pure-state construction to LeanPolar's
existing Jones action, coherency/Stokes coordinate maps, and fixed
`S₃ = -2 im(C₀₁)` convention.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace JonesVec

/-- Unit horizontal Jones basis state. -/
def horizontal : JonesVec := ![(1 : Complex), 0]

/-- The pure-state coherency matrix `ψ ψ†`. -/
def toCoherency (ψ : JonesVec) : Coherency :=
  Matrix.vecMulVec ψ (star ψ)

@[simp]
theorem toCoherency_apply (ψ : JonesVec) (i j : Fin 2) :
    ψ.toCoherency i j = ψ i * star (ψ j) := rfl

/-- Multiplying every Jones component by a unit algebraic phase leaves its
pure-state coherency matrix unchanged. -/
theorem toCoherency_globalPhase (phase : ℂ) (ψ : JonesVec)
    (hphase : phase * star phase = 1) :
    toCoherency (fun i => phase * ψ i) = toCoherency ψ := by
  ext i j
  simp only [toCoherency, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [star_mul]
  calc
    phase * ψ i * (star (ψ j) * star phase) =
        (phase * star phase) * (ψ i * star (ψ j)) := by ring
    _ = ψ i * star (ψ j) := by rw [hphase, one_mul]

/-- Unit-norm scalar multiplication leaves a Jones coherency matrix unchanged. -/
theorem toCoherency_smul_of_norm_eq_one (phase : ℂ) (ψ : JonesVec)
    (hphase : ‖phase‖ = 1) :
    toCoherency (phase • ψ) = toCoherency ψ := by
  change toCoherency (fun i => phase * ψ i) = toCoherency ψ
  apply toCoherency_globalPhase phase ψ
  simpa [Complex.star_def, hphase] using (Complex.mul_conj' phase)

/-- Total Jones intensity, as the sum of the squared complex amplitudes. -/
noncomputable def intensity (ψ : JonesVec) : ℝ :=
  ∑ i, Complex.normSq (ψ i)

/-- Pure-state coherency matrices are positive semidefinite by construction. -/
theorem toCoherency_posSemidef (ψ : JonesVec) : ψ.toCoherency.PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star ψ

/-- Pure-state coherency matrices are Hermitian. -/
theorem toCoherency_isHermitian (ψ : JonesVec) : ψ.toCoherency.IsHermitian :=
  (toCoherency_posSemidef ψ).isHermitian

/-- The coherency trace equals the Jones intensity. -/
@[simp]
theorem toCoherency_trace (ψ : JonesVec) :
    Matrix.trace ψ.toCoherency = (ψ.intensity : ℂ) := by
  simp [toCoherency, intensity, Matrix.trace_vecMulVec, dotProduct,
    Complex.mul_conj]

/-- Jones intensity is nonnegative. -/
theorem intensity_nonneg (ψ : JonesVec) : 0 ≤ ψ.intensity := by
  simp only [intensity, Fin.sum_univ_two]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Zero intensity occurs exactly for the zero Jones vector. -/
@[simp]
theorem intensity_eq_zero_iff (ψ : JonesVec) : ψ.intensity = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    simp only [intensity, Fin.sum_univ_two] at h
    have h0 : Complex.normSq (ψ 0) = 0 := by
      linarith [Complex.normSq_nonneg (ψ 0), Complex.normSq_nonneg (ψ 1)]
    have h1 : Complex.normSq (ψ 1) = 0 := by
      linarith [Complex.normSq_nonneg (ψ 0), Complex.normSq_nonneg (ψ 1)]
    apply funext
    intro i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp h0
    · exact Complex.normSq_eq_zero.mp h1
  · rintro rfl
    simp [intensity]

/-- A pure-state coherency matrix is zero exactly at the zero-intensity
boundary. -/
@[simp]
theorem toCoherency_eq_zero_iff (ψ : JonesVec) : ψ.toCoherency = 0 ↔ ψ = 0 := by
  simp [toCoherency]

/-- A two-component pure-state coherency matrix has zero determinant. -/
@[simp]
theorem toCoherency_det (ψ : JonesVec) : Matrix.det ψ.toCoherency = 0 := by
  exact Matrix.det_vecMulVec ψ (star ψ)

/-- Stokes coordinates extracted from a pure Jones state. -/
noncomputable def toStokes (ψ : JonesVec) : Stokes :=
  ψ.toCoherency.toStokes

/-- Unit algebraic global phase is invisible in Jones-induced Stokes
coordinates. -/
theorem toStokes_globalPhase (phase : ℂ) (ψ : JonesVec)
    (hphase : phase * star phase = 1) :
    toStokes (fun i => phase * ψ i) = toStokes ψ := by
  unfold toStokes
  rw [toCoherency_globalPhase phase ψ hphase]

/-- Unit-norm scalar multiplication leaves Jones-induced Stokes coordinates
unchanged. -/
theorem toStokes_smul_of_norm_eq_one (phase : ℂ) (ψ : JonesVec)
    (hphase : ‖phase‖ = 1) :
    toStokes (phase • ψ) = toStokes ψ := by
  change toStokes (fun i => phase * ψ i) = toStokes ψ
  apply toStokes_globalPhase phase ψ
  simpa [Complex.star_def, hphase] using (Complex.mul_conj' phase)

/-- Equality of pure coherency matrices forces equality of the modulus of
each corresponding Jones component. -/
theorem norm_apply_eq_of_toCoherency_eq {phi ψ : JonesVec}
    (hcoh : phi.toCoherency = ψ.toCoherency) (i : Fin 2) :
    ‖phi i‖ = ‖ψ i‖ := by
  have hii : phi i * star (phi i) = ψ i * star (ψ i) := by
    simpa only [toCoherency_apply] using congrArg (fun C => C i i) hcoh
  have hsqC : ((‖phi i‖ ^ 2 : ℝ) : ℂ) = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.star_def, Complex.mul_conj'] using hii
  have hsq : ‖phi i‖ ^ 2 = ‖ψ i‖ ^ 2 :=
    Complex.ofReal_injective hsqC
  nlinarith [norm_nonneg (phi i), norm_nonneg (ψ i)]

/-- Two nonzero Jones vectors with the same pure coherency matrix differ by a
single unit-modulus global phase.  The proof explicitly separates the two
possible nonzero pivot components, so the zero entries are not divided by. -/
theorem exists_unit_smul_eq_of_toCoherency_eq {phi ψ : JonesVec}
    (hψ : ψ ≠ 0) (hcoh : phi.toCoherency = ψ.toCoherency) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ phi = phase • ψ := by
  by_cases hψ0 : ψ 0 = 0
  · have hψ1 : ψ 1 ≠ 0 := by
      intro hψ1
      apply hψ
      funext i
      fin_cases i
      · exact hψ0
      · exact hψ1
    have hnorm := norm_apply_eq_of_toCoherency_eq hcoh (1 : Fin 2)
    have hnorm_ne : ‖ψ 1‖ ≠ 0 := norm_ne_zero_iff.mpr hψ1
    let phase : ℂ := phi 1 / ψ 1
    refine ⟨phase, ?_, ?_⟩
    · simp only [phase, Complex.norm_div, hnorm, div_self hnorm_ne]
    · have h11 : phi 1 * star (phi 1) = ψ 1 * star (ψ 1) := by
        simpa only [toCoherency_apply] using
          congrArg (fun C => C (1 : Fin 2) (1 : Fin 2)) hcoh
      have h01 : phi 0 * star (phi 1) = ψ 0 * star (ψ 1) := by
        simpa only [toCoherency_apply] using
          congrArg (fun C => C (0 : Fin 2) (1 : Fin 2)) hcoh
      have hstarψ1 : star (ψ 1) ≠ 0 := by
        intro hstar
        apply hψ1
        have := congrArg star hstar
        simpa using this
      have hcross : phi 0 * ψ 1 = phi 1 * ψ 0 := by
        apply mul_right_cancel₀ hstarψ1
        calc
          (phi 0 * ψ 1) * star (ψ 1) =
              phi 0 * (ψ 1 * star (ψ 1)) := by ring
          _ = phi 0 * (phi 1 * star (phi 1)) := by rw [← h11]
          _ = phi 1 * (phi 0 * star (phi 1)) := by ring
          _ = phi 1 * (ψ 0 * star (ψ 1)) := by rw [h01]
          _ = (phi 1 * ψ 0) * star (ψ 1) := by ring
      funext i
      fin_cases i
      · change phi 0 = (phi 1 / ψ 1) * ψ 0
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff hψ1).2 hcross
      · change phi 1 = (phi 1 / ψ 1) * ψ 1
        exact (div_mul_cancel₀ (phi 1) hψ1).symm
  · have hnorm := norm_apply_eq_of_toCoherency_eq hcoh (0 : Fin 2)
    have hnorm_ne : ‖ψ 0‖ ≠ 0 := norm_ne_zero_iff.mpr hψ0
    let phase : ℂ := phi 0 / ψ 0
    refine ⟨phase, ?_, ?_⟩
    · simp only [phase, Complex.norm_div, hnorm, div_self hnorm_ne]
    · have h00 : phi 0 * star (phi 0) = ψ 0 * star (ψ 0) := by
        simpa only [toCoherency_apply] using
          congrArg (fun C => C (0 : Fin 2) (0 : Fin 2)) hcoh
      have h10 : phi 1 * star (phi 0) = ψ 1 * star (ψ 0) := by
        simpa only [toCoherency_apply] using
          congrArg (fun C => C (1 : Fin 2) (0 : Fin 2)) hcoh
      have hstarψ0 : star (ψ 0) ≠ 0 := by
        intro hstar
        apply hψ0
        have := congrArg star hstar
        simpa using this
      have hcross : phi 1 * ψ 0 = phi 0 * ψ 1 := by
        apply mul_left_cancel₀ hstarψ0
        calc
          star (ψ 0) * (phi 1 * ψ 0) =
              phi 1 * (ψ 0 * star (ψ 0)) := by ring
          _ = phi 1 * (phi 0 * star (phi 0)) := by rw [← h00]
          _ = phi 0 * (phi 1 * star (phi 0)) := by ring
          _ = phi 0 * (ψ 1 * star (ψ 0)) := by rw [h10]
          _ = star (ψ 0) * (phi 0 * ψ 1) := by ring
      funext i
      fin_cases i
      · change phi 0 = (phi 0 / ψ 0) * ψ 0
        exact (div_mul_cancel₀ (phi 0) hψ0).symm
      · change phi 1 = (phi 0 / ψ 0) * ψ 1
        rw [div_mul_eq_mul_div]
        exact (eq_div_iff hψ0).2 hcross

/-- Every pure Jones state yields a physically admissible Stokes vector. -/
theorem toStokes_physical (ψ : JonesVec) : ψ.toStokes.Physical := by
  apply (Stokes.toCoherency_posSemidef_iff ψ.toStokes).1
  change (ψ.toCoherency.toStokes.toCoherency).PosSemidef
  rw [Coherency.toCoherency_toStokes ψ.toCoherency ψ.toCoherency_isHermitian]
  exact ψ.toCoherency_posSemidef

/-- The Stokes total intensity agrees with the Jones intensity. -/
@[simp]
theorem toStokes_s0 (ψ : JonesVec) : ψ.toStokes.s0 = ψ.intensity := by
  simp [toStokes, Coherency.toStokes, toCoherency, intensity,
    Matrix.vecMulVec_apply, Fin.sum_univ_two,
    Complex.mul_conj, Complex.normSq_apply]

/-- Descriptive compatibility name for the Jones/Stokes intensity identity. -/
theorem toStokes_s0_eq_intensity (ψ : JonesVec) :
    ψ.toStokes.s0 = ψ.intensity :=
  toStokes_s0 ψ

/-- A nonzero Jones vector yields a nonzero fully polarized Stokes state. -/
theorem toStokes_fullyPolarized {ψ : JonesVec} (hψ : ψ ≠ 0) :
    ψ.toStokes.FullyPolarized := by
  have hs0 : 0 < ψ.toStokes.s0 := by
    rw [toStokes_s0]
    exact lt_of_le_of_ne ψ.intensity_nonneg
      (Ne.symm ((intensity_eq_zero_iff ψ).not.mpr hψ))
  apply (Stokes.fullyPolarized_iff_toCoherency_det_zero hs0).2
  change Matrix.det (ψ.toCoherency.toStokes.toCoherency) = 0
  rw [Coherency.toCoherency_toStokes ψ.toCoherency ψ.toCoherency_isHermitian]
  exact ψ.toCoherency_det

/-- Pure-state construction commutes with deterministic Jones propagation:
`C(Jψ) = J C(ψ) J†`. -/
theorem toCoherency_mulVec (J : JonesMat) (ψ : JonesVec) :
    toCoherency (Matrix.mulVec J ψ) =
      JonesMat.actCoherency J (toCoherency ψ) := by
  simp only [toCoherency, JonesMat.actCoherency, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_conjTranspose, star_star]

/-- The pure Jones-to-Stokes map intertwines Jones-vector propagation with
LeanPolar's existing Stokes action. -/
theorem toStokes_mulVec (J : JonesMat) (ψ : JonesVec) :
    toStokes (Matrix.mulVec J ψ) =
      JonesMat.actStokes J (toStokes ψ) := by
  simp only [toStokes, JonesMat.actStokes, toCoherency_mulVec]
  rw [Coherency.toCoherency_toStokes ψ.toCoherency ψ.toCoherency_isHermitian]

end JonesVec

end LeanPolar
