module

public import LeanPolar.Matrix.PosSemidefFinThree
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Algebra.Order.Star.Real

/-! # The real `3 x 3` covariance PSD cone -/

@[expose] public section

namespace LeanPolar

/-- Real symmetric `3 x 3` covariance candidates.  Symmetry remains a
proposition supplied by `Matrix.PosSemidef`, rather than being hidden in a
subtype. -/
abbrev Covariance3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Real `3 x 3` positive-semidefinite matrices bundled as a Mathlib convex
cone. -/
noncomputable def covariancePSDCone3 : ConvexCone ℝ Covariance3 where
  carrier := {A | A.PosSemidef}
  smul_mem' _scale hScale _ hPSD := hPSD.smul hScale.le
  add_mem' _ hLeft _ hRight := hLeft.add hRight

@[simp]
theorem mem_covariancePSDCone3 {A : Covariance3} :
    A ∈ covariancePSDCone3 ↔ A.PosSemidef := Iff.rfl

end LeanPolar
