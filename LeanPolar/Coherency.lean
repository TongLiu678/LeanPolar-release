module

public import LeanPolar.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Coherency and Stokes coordinates

This file defines the two coordinate maps, proves that the Stokes-to-coherency
map is Hermitian, and establishes both round trips.  The coherency-to-Stokes-to-
coherency round trip is intentionally stated only for Hermitian matrices.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- Convert Stokes coordinates to their `2 × 2` coherency matrix. -/
noncomputable def toCoherency (s : Stokes) : Coherency :=
  !![
    (((s.s0 + s.s1) / 2 : ℝ) : ℂ),
      ((s.s2 : ℂ) - Complex.I * (s.s3 : ℂ)) / 2;
    ((s.s2 : ℂ) + Complex.I * (s.s3 : ℂ)) / 2,
      (((s.s0 - s.s1) / 2 : ℝ) : ℂ)
  ]

/-- Every matrix constructed from Stokes coordinates is Hermitian. -/
theorem toCoherency_isHermitian (s : Stokes) : s.toCoherency.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    apply Complex.ext <;> simp [toCoherency]

end Stokes

namespace Coherency

/-- Read Stokes coordinates from a complex `2 × 2` matrix.

For a non-Hermitian input this is only a coordinate-extraction function; the
right-inverse theorem below requires Hermiticity.
-/
def toStokes (C : Coherency) : Stokes where
  s0 := (C 0 0).re + (C 1 1).re
  s1 := (C 0 0).re - (C 1 1).re
  s2 := 2 * (C 0 1).re
  s3 := -2 * (C 0 1).im

/-- Converting Stokes coordinates to coherency and back loses no information. -/
@[simp]
theorem toStokes_toCoherency (s : Stokes) : s.toCoherency.toStokes = s := by
  ext <;> simp [toStokes, Stokes.toCoherency] <;> ring

/-- Hermitian coherency matrices are reconstructed exactly from their Stokes coordinates. -/
@[simp]
theorem toCoherency_toStokes (C : Coherency) (hC : C.IsHermitian) :
    C.toStokes.toCoherency = C := by
  have h00 : (((C 0 0).re : ℝ) : ℂ) = C 0 0 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hC.apply 0 0
  have h11 : (((C 1 1).re : ℝ) : ℂ) = C 1 1 := by
    rw [← Complex.conj_eq_iff_re]
    simpa [Complex.star_def] using hC.apply 1 1
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Stokes.toCoherency, toStokes] using h00
  · change C.toStokes.toCoherency 0 1 = C 0 1
    rw [← Complex.re_add_im (C 0 1)]
    apply Complex.ext <;> simp [Stokes.toCoherency, toStokes]
  · change C.toStokes.toCoherency 1 0 = C 1 0
    rw [← hC.apply 1 0]
    apply Complex.ext <;> simp [Stokes.toCoherency, toStokes, Complex.star_def]
    ring
  · simpa [Stokes.toCoherency, toStokes] using h11

end Coherency

end LeanPolar
