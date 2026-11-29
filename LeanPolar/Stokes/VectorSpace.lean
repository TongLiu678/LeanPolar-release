module

public import LeanPolar.Coherency
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Real vector-space structure on Stokes coordinates

The structure is transported from `Fin 4 → ℝ` through an explicit coordinate
equivalence.  This lets LeanPolar reuse Mathlib's bundled convex-cone API
without changing the repository's named `(S₀,S₁,S₂,S₃)` fields.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- Coordinate equivalence in the repository's fixed `(S₀,S₁,S₂,S₃)` order. -/
def coordinates : Stokes ≃ (Fin 4 → ℝ) where
  toFun s := ![s.s0, s.s1, s.s2, s.s3]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv s := by ext <;> rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl

noncomputable instance instAddCommGroup : AddCommGroup Stokes :=
  coordinates.addCommGroup

noncomputable instance instModule : Module ℝ Stokes :=
  coordinates.module ℝ

/-- The coordinate equivalence as a real-linear equivalence. -/
noncomputable def coordinatesLinear : Stokes ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  coordinates.linearEquiv ℝ

@[simp]
theorem coordinates_apply (s : Stokes) (i : Fin 4) :
    coordinates s i = ![s.s0, s.s1, s.s2, s.s3] i := rfl

/-- `toCoherency` is real-linear under the transported Stokes vector-space
structure. -/
noncomputable def toCoherencyLinear : Stokes →ₗ[ℝ] Coherency where
  toFun := toCoherency
  map_add' s t := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      apply Complex.ext <;>
        simp [toCoherency, coordinates, Equiv.add_def] <;> ring
  map_smul' scale s := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      apply Complex.ext <;>
        simp [toCoherency, coordinates, Equiv.smul_def] <;> ring

@[simp]
theorem toCoherencyLinear_apply (s : Stokes) :
    toCoherencyLinear s = s.toCoherency := rfl

end Stokes

end LeanPolar
