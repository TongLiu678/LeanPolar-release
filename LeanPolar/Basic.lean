module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Core polarization types

This file fixes the first LeanPolar polarization convention.  For a Stokes
vector `s`, the associated coherency matrix has upper-right entry

`(s.s2 - Complex.I * s.s3) / 2`.

Consequently, `s3 = -2 * im(C 0 1)`.  The algebraic convention is fixed here
so that later files cannot silently change the sign of `S₃`.  Connecting the
names “right circular” and “left circular” to a laboratory setup additionally
requires an explicit propagation/viewing convention.
-/

@[expose] public section

namespace LeanPolar

/-- A Jones vector is a two-component complex electric-field amplitude. -/
abbrev JonesVec := Fin 2 → ℂ

/-- A deterministic Jones optical element. -/
abbrev JonesMat := Matrix (Fin 2) (Fin 2) ℂ

/-- A `2 × 2` complex coherency matrix. -/
abbrev Coherency := Matrix (Fin 2) (Fin 2) ℂ

/-- Four real Stokes coordinates `(S₀, S₁, S₂, S₃)`. -/
@[ext]
structure Stokes where
  s0 : ℝ
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ

namespace Stokes

/-- The closed Stokes cone of physically admissible classical states. -/
def Physical (s : Stokes) : Prop :=
  0 ≤ s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 ≤ s.s0 ^ 2

/-- A nonzero Stokes state on the boundary of the Stokes cone. -/
def FullyPolarized (s : Stokes) : Prop :=
  0 < s.s0 ∧ s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 = s.s0 ^ 2

/-- Every fully polarized state is physically admissible. -/
theorem FullyPolarized.physical {s : Stokes} (h : s.FullyPolarized) : s.Physical :=
  ⟨h.1.le, h.2.le⟩

/-- Unit-intensity horizontal linear polarization. -/
def horizontal : Stokes := ⟨1, 1, 0, 0⟩

/-- Unit-intensity vertical linear polarization. -/
def vertical : Stokes := ⟨1, -1, 0, 0⟩

/-- Unit-intensity `+45°` linear polarization. -/
def diagonal : Stokes := ⟨1, 0, 1, 0⟩

/-- Unit-intensity `-45°` linear polarization. -/
def antiDiagonal : Stokes := ⟨1, 0, -1, 0⟩

/-- Unit-intensity circular state with `S₃ = +1` in LeanPolar's convention. -/
def rightCircular : Stokes := ⟨1, 0, 0, 1⟩

/-- Unit-intensity circular state with `S₃ = -1` in LeanPolar's convention. -/
def leftCircular : Stokes := ⟨1, 0, 0, -1⟩

/-- Unit-intensity completely unpolarized state. -/
def unpolarized : Stokes := ⟨1, 0, 0, 0⟩

/-- The zero-intensity boundary state. -/
def dark : Stokes := ⟨0, 0, 0, 0⟩

end Stokes

end LeanPolar
