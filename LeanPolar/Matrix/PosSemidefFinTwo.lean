module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Positive semidefinite Hermitian `2 × 2` matrices

This file records the principal-minor criterion in the exact form needed by
the Stokes/coherency development.  The reverse implication is constructive:
the zero-pivot boundary is handled separately, while a positive first pivot
uses an `LDLᴴ` factorisation.
-/

@[expose] public section

namespace LeanPolar

open Matrix
open scoped ComplexOrder

/-- A Hermitian `2 × 2` complex matrix is positive semidefinite exactly
when its two real diagonal entries and determinant are nonnegative. -/
theorem posSemidef_fin_two_iff (a d : ℝ) (z : ℂ) :
    (!![(a : ℂ), z; star z, (d : ℂ)]).PosSemidef ↔
      0 ≤ a ∧ 0 ≤ d ∧ Complex.normSq z ≤ a * d := by
  constructor
  · intro hM
    have haC : (0 : ℂ) ≤ (a : ℂ) := by
      simpa using hM.diag_nonneg (i := (0 : Fin 2))
    have hdC : (0 : ℂ) ≤ (d : ℂ) := by
      simpa using hM.diag_nonneg (i := (1 : Fin 2))
    have ha : 0 ≤ a := by simpa using haC
    have hd : 0 ≤ d := by simpa using hdC
    have hdetC :
        (0 : ℂ) ≤ ((a * d - Complex.normSq z : ℝ) : ℂ) := by
      simpa [Matrix.det_fin_two, Complex.star_def, Complex.mul_conj] using hM.det_nonneg
    have hdet : 0 ≤ a * d - Complex.normSq z := by
      simpa using (RCLike.nonneg_iff.mp hdetC).1
    exact ⟨ha, hd, by linarith⟩
  · rintro ⟨ha, hd, hz⟩
    by_cases ha0 : a = 0
    · have hnormSq : Complex.normSq z = 0 := by
        apply le_antisymm
        · simpa [ha0] using hz
        · exact Complex.normSq_nonneg z
      have hz0 : z = 0 := Complex.normSq_eq_zero.mp hnormSq
      subst a
      subst z
      have hdiag :
          (Matrix.diagonal ![(0 : ℂ), (d : ℂ)]).PosSemidef := by
        apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> simp [hd]
      have hmatrix :
          Matrix.diagonal ![(0 : ℂ), (d : ℂ)] =
            !![(0 : ℂ), 0; 0, (d : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      have htarget := hmatrix ▸ hdiag
      simpa using htarget
    · have haPos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      let r : ℝ := d - Complex.normSq z / a
      have hr : 0 ≤ r := by
        dsimp [r]
        rw [sub_nonneg, div_le_iff₀ haPos]
        simpa [mul_comm] using hz
      let D : Matrix (Fin 2) (Fin 2) ℂ :=
        Matrix.diagonal ![(a : ℂ), (r : ℂ)]
      let L : Matrix (Fin 2) (Fin 2) ℂ :=
        !![(1 : ℂ), 0; star z / (a : ℂ), 1]
      have hD : D.PosSemidef := by
        dsimp [D]
        apply Matrix.PosSemidef.diagonal
        intro i
        fin_cases i <;> simp [ha, hr]
      have hfactor :
          L * D * Lᴴ = !![(a : ℂ), z; star z, (d : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j
        all_goals
          simp [L, D, Matrix.mul_apply, Matrix.vecMul_eq_sum, Matrix.diagonal_apply,
            Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self, r]
        all_goals field_simp [ha0]
        all_goals ring_nf
      rw [← hfactor]
      exact hD.mul_mul_conjTranspose_same L

end LeanPolar
