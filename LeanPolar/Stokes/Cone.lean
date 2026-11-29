module

public import LeanPolar.Coherency
public import LeanPolar.Matrix.PosSemidefFinTwo
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Linarith

/-!
# The Stokes cone and positive-semidefinite coherency matrices

This file identifies physical Stokes vectors with positive-semidefinite
coherency matrices.  The proof reduces the matrix statement to the explicit
`2 × 2` Hermitian criterion in `LeanPolar.Matrix.PosSemidefFinTwo` and then
closes the remaining real inequalities algebraically.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Stokes

/-- The trace of the coherency matrix is the total intensity `S₀`. -/
@[simp]
theorem toCoherency_trace (s : Stokes) :
    Matrix.trace s.toCoherency = (s.s0 : ℂ) := by
  rw [Matrix.trace_fin_two]
  apply Complex.ext
  · simp [toCoherency]
    ring
  · simp [toCoherency]

/-- The determinant measures the slack in the Stokes-cone inequality. -/
@[simp]
theorem toCoherency_det (s : Stokes) :
    Matrix.det s.toCoherency =
      (((s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2) / 4 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [toCoherency, -Complex.ofReal_pow] <;> ring

/-- A Stokes vector is physically admissible exactly when its coherency
matrix is positive semidefinite. -/
theorem toCoherency_posSemidef_iff (s : Stokes) :
    s.toCoherency.PosSemidef ↔ s.Physical := by
  let a : ℝ := (s.s0 + s.s1) / 2
  let d : ℝ := (s.s0 - s.s1) / 2
  let z : ℂ := ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2
  have hmatrix :
      s.toCoherency = !![(a : ℂ), z; star z, (d : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      apply Complex.ext <;>
        simp [toCoherency, a, d, z]
  have hnorm :
      Complex.normSq z = (s.s2 ^ 2 + s.s3 ^ 2) / 4 := by
    simp [z, Complex.normSq_apply]
    ring
  rw [hmatrix, posSemidef_fin_two_iff, hnorm]
  constructor
  · rintro ⟨ha, hd, hz⟩
    constructor
    · dsimp [a, d] at ha hd
      linarith
    · dsimp [a, d] at hz
      nlinarith
  · rintro ⟨hs0, hcone⟩
    have hs1sq : s.s1 ^ 2 ≤ s.s0 ^ 2 := by
      nlinarith [sq_nonneg s.s2, sq_nonneg s.s3]
    have hs1bounds : -s.s0 ≤ s.s1 ∧ s.s1 ≤ s.s0 :=
      abs_le_of_sq_le_sq' hs1sq hs0
    refine ⟨?_, ?_, ?_⟩
    · dsimp [a]
      linarith [hs1bounds.1]
    · dsimp [d]
      linarith [hs1bounds.2]
    · dsimp [a, d]
      nlinarith

end Stokes

end LeanPolar
