module

public import LeanPolar.Mueller.Basic
public import LeanPolar.Mueller.OperationalPhysicality
public import LeanPolar.Mueller.OperationalAction

@[expose] public section

namespace LeanPolar

namespace Examples

/-- Regression fixture: the operational action theorem is callable from an
application-facing module without unfolding its witness implementation. -/
theorem operational_action_preserves_physical
    {M : MuellerMatrix} (witness : MuellerEnsemble.FiniteOperationalWitness M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).Physical :=
  witness.act_physical s hs

/-- Regression fixture for the pure-state trace boundary. -/
theorem operational_action_trace_bound
    {M : MuellerMatrix}
    (witness : MuellerEnsemble.FiniteOperationalWitness M)
    (ψ : JonesVec) :
    MuellerEnsemble.coherencyIntensity (M.act ψ.toStokes).toCoherency ≤
      MuellerEnsemble.coherencyIntensity ψ.toStokes.toCoherency :=
  witness.act_trace_nonincreasing_pure ψ

/-- Regression fixture for callers that only have the existential
operational-physicality predicate. -/
theorem existential_operational_action_preserves_physical
    {M : MuellerMatrix} (hM : MuellerEnsemble.FiniteOperationallyPhysical M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).Physical :=
  hM.act_physical s hs

/-- Regression fixture for the existential pure-state trace boundary. -/
theorem existential_operational_action_trace_bound
    {M : MuellerMatrix}
    (hM : MuellerEnsemble.FiniteOperationallyPhysical M)
    (ψ : JonesVec) :
    MuellerEnsemble.coherencyIntensity (M.act ψ.toStokes).toCoherency ≤
      MuellerEnsemble.coherencyIntensity ψ.toStokes.toCoherency :=
  hM.act_trace_nonincreasing_pure ψ

end Examples

end LeanPolar
