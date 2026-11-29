module

public import LeanPolar.Jones.State

/-!
# Regression checks for pure-state phase equivalence

These named examples keep the public theorem boundary explicit: unit-modulus
global phase is invisible to coherency/Stokes coordinates, and equality of
nonzero pure coherencies has no ambiguity beyond such a phase.
-/

@[expose] public section

namespace LeanPolar.Examples.PureStateEquivalenceChecks

open LeanPolar

theorem unitPhase_preserves_coherency (phase : ℂ) (psi : JonesVec)
    (hphase : ‖phase‖ = 1) :
    JonesVec.toCoherency (phase • psi) = JonesVec.toCoherency psi := by
  exact JonesVec.toCoherency_smul_of_norm_eq_one phase psi hphase

theorem unitPhase_preserves_stokes (phase : ℂ) (psi : JonesVec)
    (hphase : ‖phase‖ = 1) :
    JonesVec.toStokes (phase • psi) = JonesVec.toStokes psi := by
  exact JonesVec.toStokes_smul_of_norm_eq_one phase psi hphase

theorem equal_nonzero_pure_coherencies_differ_by_unit_phase
    {psi phi : JonesVec} (hpsi : psi ≠ 0)
    (hcoh : JonesVec.toCoherency phi = JonesVec.toCoherency psi) :
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ phi = phase • psi := by
  exact JonesVec.exists_unit_smul_eq_of_toCoherency_eq hpsi hcoh

end LeanPolar.Examples.PureStateEquivalenceChecks
