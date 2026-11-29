module

public import LeanPolar.Stokes.Poincare
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Normalized Stokes states and the Poincare closed ball

This file packages the set-level correspondence between unit-intensity
physical Stokes states and the three-dimensional closed unit ball.  The ball
is represented by its three named Stokes coordinates and the algebraic
inequality `p1 ^ 2 + p2 ^ 2 + p3 ^ 2 <= 1`; no topological or smooth
structure is claimed here.

The intensity normalization excludes the zero-intensity state.  Under that
normalization, fully polarized states are exactly the boundary sphere, while
states that are not fully polarized are exactly the strict interior.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- Three normalized polarization coordinates in LeanPolar's fixed
`(S1,S2,S3)` order. -/
@[ext]
structure PoincareCoordinates where
  p1 : ℝ
  p2 : ℝ
  p3 : ℝ

namespace PoincareCoordinates

/-- Squared Euclidean radius in Poincare coordinates. -/
def normSq (p : PoincareCoordinates) : ℝ :=
  p.p1 ^ 2 + p.p2 ^ 2 + p.p3 ^ 2

/-- The algebraic unit sphere in Poincare coordinates. -/
def OnSphere (p : PoincareCoordinates) : Prop :=
  p.normSq = 1

/-- The strict interior of the algebraic unit ball. -/
def InInterior (p : PoincareCoordinates) : Prop :=
  p.normSq < 1

end PoincareCoordinates

/-- Points of the closed unit Poincare ball, represented by the squared-radius
inequality. -/
abbrev PoincareClosedBall :=
  {p : PoincareCoordinates // p.normSq ≤ 1}

/-- Unit-intensity physically admissible Stokes states. -/
abbrev NormalizedPhysicalStokes :=
  {s : Stokes // s.Physical ∧ s.s0 = 1}

namespace NormalizedPhysicalStokes

/-- A normalized physical Stokes state has strictly positive intensity, so
the zero-intensity state is absent from this representation. -/
theorem intensity_pos (s : NormalizedPhysicalStokes) : 0 < s.1.s0 := by
  rw [s.2.2]
  norm_num

/-- Forget the fixed intensity and retain the three normalized polarization
coordinates. -/
def toPoincareClosedBall (s : NormalizedPhysicalStokes) : PoincareClosedBall :=
  ⟨⟨s.1.s1, s.1.s2, s.1.s3⟩, by
    simpa [PoincareCoordinates.normSq, s.2.2] using s.2.1.2⟩

/-- Insert unit intensity into a point of the Poincare closed ball. -/
def ofPoincareClosedBall (p : PoincareClosedBall) : NormalizedPhysicalStokes :=
  ⟨⟨1, p.1.p1, p.1.p2, p.1.p3⟩, by
    constructor
    · constructor
      · norm_num
      · simpa [PoincareCoordinates.normSq] using p.2
    · rfl⟩

@[simp]
theorem ofPoincareClosedBall_toPoincareClosedBall
    (s : NormalizedPhysicalStokes) :
    ofPoincareClosedBall (toPoincareClosedBall s) = s := by
  apply Subtype.ext
  ext <;> simp [ofPoincareClosedBall, toPoincareClosedBall, s.2.2]

@[simp]
theorem toPoincareClosedBall_ofPoincareClosedBall
    (p : PoincareClosedBall) :
    toPoincareClosedBall (ofPoincareClosedBall p) = p := by
  apply Subtype.ext
  ext <;> rfl

/-- Unit-intensity physical Stokes states are equivalent to points of the
three-dimensional closed Poincare ball. -/
def equivPoincareClosedBall :
    NormalizedPhysicalStokes ≃ PoincareClosedBall where
  toFun := toPoincareClosedBall
  invFun := ofPoincareClosedBall
  left_inv := ofPoincareClosedBall_toPoincareClosedBall
  right_inv := toPoincareClosedBall_ofPoincareClosedBall

@[simp]
theorem equivPoincareClosedBall_apply (s : NormalizedPhysicalStokes) :
    equivPoincareClosedBall s = toPoincareClosedBall s := rfl

@[simp]
theorem equivPoincareClosedBall_symm_apply (p : PoincareClosedBall) :
    equivPoincareClosedBall.symm p = ofPoincareClosedBall p := rfl

/-- On normalized physical states, full polarization is exactly membership on
the boundary sphere of the Poincare ball. -/
theorem fullyPolarized_iff_onSphere (s : NormalizedPhysicalStokes) :
    s.1.FullyPolarized ↔
      (toPoincareClosedBall s).1.OnSphere := by
  constructor
  · intro hs
    simpa [toPoincareClosedBall, PoincareCoordinates.OnSphere,
      PoincareCoordinates.normSq, s.2.2] using hs.2
  · intro hsphere
    refine ⟨s.intensity_pos, ?_⟩
    simpa [toPoincareClosedBall, PoincareCoordinates.OnSphere,
      PoincareCoordinates.normSq, s.2.2] using hsphere

/-- On normalized physical states, failure of full polarization is exactly
membership in the strict interior of the Poincare ball. -/
theorem not_fullyPolarized_iff_inInterior (s : NormalizedPhysicalStokes) :
    ¬s.1.FullyPolarized ↔
      (toPoincareClosedBall s).1.InInterior := by
  rw [fullyPolarized_iff_onSphere]
  have hle := (toPoincareClosedBall s).2
  constructor
  · intro hnot
    exact lt_of_le_of_ne hle hnot
  · intro hlt heq
    unfold PoincareCoordinates.InInterior at hlt
    unfold PoincareCoordinates.OnSphere at heq
    linarith

end NormalizedPhysicalStokes

namespace PoincareClosedBall

/-- Every closed-ball point is either in the strict interior or on the unit
sphere. -/
theorem inInterior_or_onSphere (p : PoincareClosedBall) :
    p.1.InInterior ∨ p.1.OnSphere := by
  unfold PoincareCoordinates.InInterior PoincareCoordinates.OnSphere
  exact lt_or_eq_of_le p.2

end PoincareClosedBall

end Stokes

end LeanPolar
