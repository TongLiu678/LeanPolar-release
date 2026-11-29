module

public import LeanPolar.Reconstruction.IdealFullStokes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cone-aligned full-Stokes reconstruction

The raw six-state inverse can leave the Stokes cone under independent channel
perturbations.  This module defines a simple checked postprocessor that keeps
total intensity and contracts all three polarized coordinates by the same
factor.  It is a radial contraction toward the unpolarized axis, not an
orthogonal projection onto the Lorentz cone.
-/

@[expose] public section

namespace LeanPolar

namespace ConeAlignedFullStokes

/-- Keep total intensity and contract the polarized Stokes coordinates. -/
def contract (scale : ℝ) (s : Stokes) : Stokes where
  s0 := s.s0
  s1 := scale * s.s1
  s2 := scale * s.s2
  s3 := scale * s.s3

@[simp]
theorem contract_zero (s : Stokes) : contract 0 s = ⟨s.s0, 0, 0, 0⟩ := by
  ext <;> simp [contract]

@[simp]
theorem contract_one (s : Stokes) : contract 1 s = s := by
  ext <;> simp [contract]

/-- Contracting by a factor in `[0,1]` preserves every physical Stokes state. -/
theorem contract_physical {scale : ℝ} {s : Stokes}
    (hScaleNonnegative : 0 ≤ scale) (hScaleUpper : scale ≤ 1)
    (hPhysical : s.Physical) : (contract scale s).Physical := by
  rcases hPhysical with ⟨hIntensity, hCone⟩
  constructor
  · simpa [contract] using hIntensity
  · have hScaleSquare : scale ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hScaleNonnegative (sub_nonneg.mpr hScaleUpper)]
    have hPolarizedNonnegative :
        0 ≤ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 := by positivity
    change
      (scale * s.s1) ^ 2 + (scale * s.s2) ^ 2 + (scale * s.s3) ^ 2 ≤
        s.s0 ^ 2
    calc
      (scale * s.s1) ^ 2 + (scale * s.s2) ^ 2 + (scale * s.s3) ^ 2 =
          scale ^ 2 * (s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2) := by ring
      _ ≤ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 := by nlinarith
      _ ≤ s.s0 ^ 2 := hCone

/-- A scalar contraction error consists of propagated raw error plus the
explicit bias from shrinking the truth coordinate. -/
theorem contracted_coordinate_error {scale estimate truth error : ℝ}
    (hScaleNonnegative : 0 ≤ scale) (hScaleUpper : scale ≤ 1)
    (hError : |estimate - truth| ≤ error) :
    |scale * estimate - truth| ≤
      (1 - scale) * |truth| + scale * error := by
  calc
    |scale * estimate - truth| =
        |scale * (estimate - truth) + (scale - 1) * truth| := by
          congr 1
          ring
    _ ≤ |scale * (estimate - truth)| + |(scale - 1) * truth| :=
      abs_add_le _ _
    _ = scale * |estimate - truth| + (1 - scale) * |truth| := by
      rw [abs_mul, abs_of_nonneg hScaleNonnegative, abs_mul,
        abs_of_nonpos (sub_nonpos.mpr hScaleUpper)]
      ring
    _ ≤ scale * error + (1 - scale) * |truth| :=
      add_le_add (mul_le_mul_of_nonneg_left hError hScaleNonnegative) le_rfl
    _ = (1 - scale) * |truth| + scale * error := by ring

/-- Apply the cone-aligned contraction after the exact six-state inverse. -/
def reconstruct (scale : ℝ) (measurement : IdealSixAnalyzer.Measurement) : Stokes :=
  contract scale (IdealFullStokes.reconstruct measurement)

/-- With unit scale, cone-aligned reconstruction retains the exact ideal
full-Stokes round trip. -/
theorem reconstruct_one_measure (s : Stokes) :
    reconstruct 1 (IdealSixAnalyzer.measure s) = s := by
  simp [reconstruct, IdealFullStokes.reconstruct_measure]

/-- On ideal measurements, any scale in `[0,1]` maps physical truth to a
physical contracted estimate. -/
theorem reconstruct_measure_physical {scale : ℝ} {s : Stokes}
    (hScaleNonnegative : 0 ≤ scale) (hScaleUpper : scale ≤ 1)
    (hPhysical : s.Physical) :
    (reconstruct scale (IdealSixAnalyzer.measure s)).Physical := by
  rw [reconstruct, IdealFullStokes.reconstruct_measure]
  exact contract_physical hScaleNonnegative hScaleUpper hPhysical

end ConeAlignedFullStokes

end LeanPolar
