module

public import LeanPolar.Jones.State

/-!
# Pure-state Jones/Stokes commuting diagram

This module exposes the central commuting relation for deterministic pure-state
polarization.  It reuses the state and induced-Mueller semantics already proved
in `LeanPolar.Jones.State`; no laboratory handedness convention is asserted.
-/

@[expose] public section

namespace LeanPolar

/-- Passing a pure Jones state through a Jones device and then converting to
Stokes coordinates agrees exactly with first converting to Stokes coordinates
and then applying the Jones-induced Mueller transformation.

This is the pure-state commuting square used by the unified polarization
theory; it is an exact algebraic statement under LeanPolar's fixed convention.
-/
theorem inducedMueller_pureState_commutes (J : JonesMat) (ψ : JonesVec) :
    (inducedMueller J).act (JonesVec.toStokes ψ) =
      JonesVec.toStokes (Matrix.mulVec J ψ) := by
  rw [inducedMueller_act, JonesVec.toStokes_mulVec]

end LeanPolar
