module

public import LeanPolar.Jones.State
public import LeanPolar.Matrix.PosSemidefFinTwo
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Converse representation for pure coherency matrices

The forward map `ψ ↦ ψ ψ†` was already available in `Jones.State`.  This
module proves its exact two-dimensional converse on the positive-semidefinite,
zero-determinant boundary.  The zero matrix is included and is represented by
the zero Jones vector; a separate theorem records that nonzero matrices have
nonzero factors.

The proof is constructive and handles the zero first-pivot case separately.
It therefore avoids treating the necessary condition `det C = 0` as sufficient
without the positive-semidefinite hypothesis.
-/

@[expose] public section

namespace LeanPolar

open ComplexConjugate
open scoped ComplexOrder

namespace JonesVec

/-- Construct a Jones factor for an explicit Hermitian `2 × 2` matrix whose
diagonal entries are nonnegative and whose determinant vanishes. -/
private theorem exists_factor_fin_two
    (a d : ℝ) (z : ℂ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hnorm : Complex.normSq z = a * d) :
    ∃ ψ : JonesVec,
      ψ.toCoherency = !![(a : ℂ), z; star z, (d : ℂ)] := by
  by_cases ha0 : a = 0
  · have hnorm0 : Complex.normSq z = 0 := by simpa [ha0] using hnorm
    have hz0 : z = 0 := Complex.normSq_eq_zero.mp hnorm0
    let r : ℝ := Real.sqrt d
    have hr2 : r * r = d := by
      simpa [r] using Real.mul_self_sqrt hd
    let ψ : JonesVec := ![(0 : ℂ), (r : ℂ)]
    refine ⟨ψ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change (0 : ℂ) * star (0 : ℂ) = (a : ℂ)
      simp [ha0]
    · change (0 : ℂ) * star (r : ℂ) = z
      simp [hz0]
    · change (r : ℂ) * star (0 : ℂ) = star z
      simp [hz0]
    · change (r : ℂ) * star (r : ℂ) = (d : ℂ)
      simpa [Complex.star_def] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr2
  · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    let r : ℝ := Real.sqrt a
    have hrPos : 0 < r := by simpa [r] using Real.sqrt_pos.2 haPos
    have hr0R : r ≠ 0 := ne_of_gt hrPos
    have hr0C : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0R
    have hr2 : r * r = a := by
      simpa [r] using Real.mul_self_sqrt ha
    let w : ℂ := conj z / (r : ℂ)
    have hwStar : star w = z / (r : ℂ) := by
      simp [w]
    have hwNorm : Complex.normSq w = d := by
      dsimp [w]
      rw [Complex.normSq_div, Complex.normSq_conj,
        Complex.normSq_ofReal, hr2, hnorm]
      exact (div_eq_iff ha0).2 (mul_comm a d)
    let ψ : JonesVec := ![(r : ℂ), w]
    refine ⟨ψ, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · change (r : ℂ) * star (r : ℂ) = (a : ℂ)
      simpa [Complex.star_def] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr2
    · change (r : ℂ) * star w = z
      rw [hwStar]
      rw [mul_comm]
      exact div_mul_cancel₀ z hr0C
    · change w * star (r : ℂ) = star z
      dsimp [w]
      simp only [Complex.conj_ofReal]
      exact div_mul_cancel₀ (conj z) hr0C
    · change w * star w = (d : ℂ)
      rw [Complex.star_def, Complex.mul_conj]
      exact congrArg (fun x : ℝ ↦ (x : ℂ)) hwNorm

/-- Every positive-semidefinite `2 × 2` coherency matrix with zero determinant
is the outer product of a Jones vector with its conjugate transpose.

Positive semidefiniteness is essential: determinant zero alone does not imply
that such a Jones factor exists. -/
theorem exists_toCoherency_eq_of_posSemidef_det_eq_zero
    (C : Coherency) (hC : C.PosSemidef) (hdet : Matrix.det C = 0) :
    ∃ ψ : JonesVec, ψ.toCoherency = C := by
  let a : ℝ := (C 0 0).re
  let d : ℝ := (C 1 1).re
  let z : ℂ := C 0 1
  have hHerm : C.IsHermitian := hC.isHermitian
  have h00 : ((a : ℝ) : ℂ) = C 0 0 := by
    dsimp [a]
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hHerm.apply 0 0
  have h11 : ((d : ℝ) : ℂ) = C 1 1 := by
    dsimp [d]
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hHerm.apply 1 1
  have h10 : star z = C 1 0 := by
    simpa [z] using hHerm.apply 1 0
  have hshape : C = !![(a : ℂ), z; star z, (d : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00.symm
    · rfl
    · exact h10.symm
    · exact h11.symm
  have hshapePSD : (!![(a : ℂ), z; star z, (d : ℂ)]).PosSemidef :=
    hshape ▸ hC
  rcases (posSemidef_fin_two_iff a d z).1 hshapePSD with ⟨ha, hd, _⟩
  have hshapeDet : Matrix.det !![(a : ℂ), z; star z, (d : ℂ)] = 0 :=
    hshape ▸ hdet
  have hnorm : Complex.normSq z = a * d := by
    have h := congrArg Complex.re hshapeDet
    simp [Matrix.det_fin_two, Complex.mul_conj] at h
    linarith
  obtain ⟨ψ, hψ⟩ := exists_factor_fin_two a d z ha hd hnorm
  exact ⟨ψ, hψ.trans hshape.symm⟩

/-- The factor of a nonzero pure coherency matrix can be chosen nonzero. -/
theorem exists_ne_zero_and_toCoherency_eq_of_posSemidef_det_eq_zero
    (C : Coherency) (hC : C.PosSemidef) (hdet : Matrix.det C = 0)
    (hC0 : C ≠ 0) :
    ∃ ψ : JonesVec, ψ ≠ 0 ∧ ψ.toCoherency = C := by
  obtain ⟨ψ, hψ⟩ :=
    exists_toCoherency_eq_of_posSemidef_det_eq_zero C hC hdet
  refine ⟨ψ, ?_, hψ⟩
  intro hzero
  apply hC0
  rw [← hψ, hzero]
  exact (toCoherency_eq_zero_iff 0).2 rfl

end JonesVec

end LeanPolar
