module

public import LeanPolar.Basic

/-!
# Linear-Stokes measurement coordinates

This file exposes the `(S₀, S₁, S₂)` coordinates used by a linear polarimeter.
It does not normalize the Stokes vector and does not introduce a second Stokes
type.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- A Stokes vector lies in the linear-polarization subspace when `S₃ = 0`. -/
def Linear (s : Stokes) : Prop := s.s3 = 0

/-- The exact, unnormalized `(S₀, S₁, S₂)` coordinate view of a Stokes vector. -/
def linearCoordinates (s : Stokes) : Fin 3 → ℝ :=
  ![s.s0, s.s1, s.s2]

end Stokes

/-- Four analyzer coefficients acting on the three linear Stokes coordinates. -/
abbrev LinearModulation := Matrix (Fin 4) (Fin 3) ℝ

/-- The four exact intensity channels returned by a linear polarimeter. -/
abbrev LinearMeasurement := Fin 4 → ℝ

namespace LinearPolarimeter

/-- Apply a coefficient-level modulation matrix to `(S₀, S₁, S₂)`. -/
def measure (modulation : LinearModulation) (s : Stokes) : LinearMeasurement :=
  Matrix.mulVec modulation s.linearCoordinates

end LinearPolarimeter

end LeanPolar
