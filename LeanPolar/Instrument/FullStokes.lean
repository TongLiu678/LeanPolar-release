module

public import LeanPolar.Basic

/-!
# Full-Stokes measurement coordinates

This module exposes all four unnormalized Stokes coordinates.  Unlike the
linear-polarimeter interface, a full-Stokes modulation matrix may have a
nonzero `S₃` column and can therefore encode circular-polarization sensitivity.
-/

@[expose] public section

namespace LeanPolar

namespace Stokes

/-- The exact, unnormalized `(S₀,S₁,S₂,S₃)` coordinate view. -/
def fullCoordinates (s : Stokes) : Fin 4 → ℝ :=
  ![s.s0, s.s1, s.s2, s.s3]

end Stokes

/-- A coefficient-level modulation matrix with arbitrary output channels and
all four Stokes coordinates. -/
abbrev FullStokesModulation (channels : Type) := Matrix channels (Fin 4) ℝ

/-- A measurement indexed by an arbitrary analyzer-channel type. -/
abbrev FullStokesMeasurement (channels : Type) := channels → ℝ

namespace FullStokesPolarimeter

/-- Apply a full-Stokes modulation matrix to `(S₀,S₁,S₂,S₃)`. -/
def measure {channels : Type} (modulation : FullStokesModulation channels)
    (s : Stokes) : FullStokesMeasurement channels :=
  Matrix.mulVec modulation s.fullCoordinates

end FullStokesPolarimeter

end LeanPolar
