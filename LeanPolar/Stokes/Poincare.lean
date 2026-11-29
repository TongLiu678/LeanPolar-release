module

public import LeanPolar.Stokes.Cone
import Mathlib.Tactic.NormNum

/-!
# Normalized Stokes / Poincaré invariants

This module names the two scalar invariants that are useful when a Stokes
state is viewed on the Poincaré ball: the squared normalized radius and the
determinant slack of its coherency matrix.  The statements use LeanPolar's
fixed `(S₀,S₁,S₂,S₃)` convention and deliberately avoid identifying the
algebraic `rightCircular`/`leftCircular` labels with a laboratory handedness
without an additional propagation/viewing convention.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Stokes

/-- Squared radius of the normalized Stokes point in the Poincaré ball.

The definition is total; the value at zero intensity is set to zero so that
the theorem below can state its positive-intensity hypothesis explicitly. -/
noncomputable def poincareRadiusSq (s : Stokes) : ℝ :=
  (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) / s.s0 ^ 2

/-- A physical positive-intensity Stokes state lies in the closed Poincaré
ball. -/
theorem physical_poincareRadiusSq_le_one {s : Stokes} (hs : s.Physical)
    (hs0 : 0 < s.s0) : poincareRadiusSq s ≤ 1 := by
  dsimp [poincareRadiusSq]
  apply (div_le_iff₀ (sq_pos_of_pos hs0)).2
  simpa using hs.2

/-- A nonzero fully polarized state lies on the Poincaré sphere. -/
theorem fullyPolarized_poincareRadiusSq_eq_one {s : Stokes}
    (hs : s.FullyPolarized) : poincareRadiusSq s = 1 := by
  dsimp [poincareRadiusSq]
  rw [hs.2]
  field_simp [ne_of_gt hs.1]

/-- For positive intensity, the coherency determinant vanishes exactly on
the fully polarized boundary. -/
theorem fullyPolarized_iff_toCoherency_det_zero {s : Stokes} (hs0 : 0 < s.s0) :
    s.FullyPolarized ↔ Matrix.det s.toCoherency = 0 := by
  rw [toCoherency_det]
  constructor
  · intro hs
    have hslack : s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2 = 0 := by
      linarith [hs.2]
    rw [hslack]
    norm_num
  · intro hdet
    have hdet' :
        (s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2) / 4 = 0 := by
      exact_mod_cast hdet
    refine ⟨hs0, ?_⟩
    linarith

/-- The coherency determinant is the nonnegative slack from the Poincaré
sphere for a physical Stokes state. -/
theorem physical_toCoherency_det_nonneg {s : Stokes} (hs : s.Physical) :
    0 ≤ (Matrix.det s.toCoherency).re := by
  rw [toCoherency_det]
  change 0 ≤
    (s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2) / 4
  have hslack : 0 ≤ s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2 := by
    linarith [hs.2]
  exact div_nonneg hslack (by norm_num)

end Stokes

end LeanPolar
