module

public import LeanPolar.Stokes.VectorSpace
public import LeanPolar.Stokes.Cone
import Mathlib.Tactic.Ring

/-!
# Convex mixtures of polarization states

A coherent Jones sum and a non-coherent statistical mixture are different
operations.  This module records the latter at the Stokes/coherency level:
convex combinations of physically admissible Stokes states remain physically
admissible.  It is a convexity theorem, not a classification of all
depolarizing Mueller systems.
-/

@[expose] public section

namespace LeanPolar
open scoped ComplexOrder

namespace Stokes

/-- A real convex mixture in the fixed Stokes coordinate space. -/
noncomputable def mixture (p : ℝ) (s₁ s₂ : Stokes) : Stokes :=
  p • s₁ + (1 - p) • s₂

/-- Convex mixtures preserve physical admissibility. -/
theorem mixture_physical
    (p : ℝ) (s₁ s₂ : Stokes)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ : s₁.Physical) (h₂ : s₂.Physical) :
    (mixture p s₁ s₂).Physical := by
  apply (Stokes.toCoherency_posSemidef_iff (mixture p s₁ s₂)).1
  unfold mixture
  change
    (Stokes.toCoherencyLinear
        (p • s₁ + (1 - p) • s₂)).PosSemidef
  rw [map_add, map_smul, map_smul]
  have hp2 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h₁' : (Stokes.toCoherency s₁).PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s₁).2 h₁
  have h₂' : (Stokes.toCoherency s₂).PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s₂).2 h₂
  exact h₁'.smul (α := ℝ) hp0 |>.add (h₂'.smul (α := ℝ) hp2)

/-- Mixture endpoints reduce to the corresponding state. -/
@[simp]
theorem mixture_zero (s₁ s₂ : Stokes) :
    mixture 0 s₁ s₂ = s₂ := by
  simp [mixture]

@[simp]
theorem mixture_one (s₁ s₂ : Stokes) :
    mixture 1 s₁ s₂ = s₁ := by
  simp [mixture]

end Stokes

namespace Coherency

/-- The same convex mixture written directly on coherency matrices. -/
noncomputable def mixture (p : ℝ) (C₁ C₂ : Coherency) : Coherency :=
  p • C₁ + (1 - p) • C₂

theorem mixture_posSemidef
    (p : ℝ) (C₁ C₂ : Coherency)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (h₁ : C₁.PosSemidef) (h₂ : C₂.PosSemidef) :
    (mixture p C₁ C₂).PosSemidef := by
  unfold mixture
  have hp2 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  exact h₁.smul (α := ℝ) hp0 |>.add (h₂.smul (α := ℝ) hp2)

@[simp]
theorem stokes_toCoherency_mixture
    (p : ℝ) (s₁ s₂ : Stokes) :
    (Stokes.mixture p s₁ s₂).toCoherency =
      mixture p s₁.toCoherency s₂.toCoherency := by
  unfold Stokes.mixture mixture
  change
    Stokes.toCoherencyLinear
        (p • s₁ + (1 - p) • s₂) =
      p • s₁.toCoherency + (1 - p) • s₂.toCoherency
  rw [map_add, map_smul, map_smul]
  rfl

end Coherency

end LeanPolar
