module

public import LeanPolar.Mueller.OperationalPhysicality

/-!
# Operational Mueller action at the coherency/Stokes interface

The covariance and operational layers already show that a weighted finite
Jones family has a PSD covariance and a completely-positive coherency action.
This file supplies the missing representation link: the real Mueller action
on Stokes coordinates is exactly the Stokes image of the corresponding
weighted coherency action.  The theorem is deliberately restricted to the
declared finite Jones-family model; it is not a characterization of all
laboratory Mueller systems.
-/

@[expose] public section

namespace LeanPolar

namespace MuellerEnsemble

private theorem MuellerMatrix.act_smul_left (a : ℝ) (M : MuellerMatrix)
    (s : Stokes) :
    (a • M).act s = a • M.act s := by
  apply Stokes.coordinates.injective
  funext j
  fin_cases j
  all_goals
    simp [MuellerMatrix.act, Stokes.coordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Equiv.smul_def] <;>
    ring

private theorem MuellerMatrix.act_sum (M : Fin 4 → MuellerMatrix) (s : Stokes) :
    (∑ i, M i).act s = ∑ i, (M i).act s := by
  apply Stokes.coordinates.injective
  funext j
  fin_cases j
  all_goals
    simp [MuellerMatrix.act, Stokes.coordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Equiv.add_def] <;>
    ring

private theorem toCoherency_actStokes (J : JonesMat) (s : Stokes) :
    (JonesMat.actStokes J s).toCoherency =
      JonesMat.actCoherency J s.toCoherency := by
  unfold JonesMat.actStokes
  rw [Coherency.toCoherency_toStokes]
  exact JonesMat.actCoherency_isHermitian J s.toCoherency
    (Stokes.toCoherency_isHermitian s)

/-- The weighted Mueller action and weighted Jones-family coherency action
are the same map viewed in the two repository representations. -/
theorem weightedInducedMueller_act_toCoherency
    (w : EnsembleWeights) (K : JonesEnsemble) (s : Stokes) :
    ((weightedInducedMueller w K).act s).toCoherency =
      weightedActCoherency w K s.toCoherency := by
  rw [weightedInducedMueller, MuellerMatrix.act_sum]
  simp_rw [MuellerMatrix.act_smul_left, LeanPolar.inducedMueller_act]
  change
    (Stokes.toCoherencyLinear
      (∑ i, (w i) • JonesMat.actStokes (K i) s)) =
      weightedActCoherency w K s.toCoherency
  rw [map_sum]
  simp_rw [map_smul, Stokes.toCoherencyLinear_apply,
    toCoherency_actStokes]
  rfl

/-- A finite operational witness maps a physical Stokes state to a physical
Stokes state.  This uses the declared Jones-family model and does not claim a
complete characterization of arbitrary laboratory Mueller matrices. -/
theorem FiniteOperationalWitness.act_physical
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).Physical := by
  apply (Stokes.toCoherency_posSemidef_iff (M.act s)).1
  rw [witness.representation, weightedInducedMueller_act_toCoherency]
  exact weightedActCoherency_posSemidef witness.weights witness.ensemble
    s.toCoherency witness.weights_nonneg
    ((Stokes.toCoherency_posSemidef_iff s).2 hs)

/-- For a pure Jones input, the operational Mueller action has the same
trace/intensity bound as its coherency witness. -/
theorem FiniteOperationalWitness.act_trace_nonincreasing_pure
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M)
    (ψ : JonesVec) :
    MuellerEnsemble.coherencyIntensity (M.act ψ.toStokes).toCoherency ≤
      MuellerEnsemble.coherencyIntensity ψ.toStokes.toCoherency := by
  rw [witness.representation, weightedInducedMueller_act_toCoherency]
  have hround : ψ.toStokes.toCoherency = ψ.toCoherency :=
    Coherency.toCoherency_toStokes ψ.toCoherency ψ.toCoherency_isHermitian
  simpa only [hround] using witness.trace_nonincreasing ψ

/-- The existential operational predicate exposes the same physicality
preservation theorem without requiring callers to unpack a witness. -/
theorem FiniteOperationallyPhysical.act_physical
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).Physical := by
  rcases hM with ⟨witness⟩
  exact witness.act_physical s hs

/-- The existential operational predicate also exposes the pure-state
trace/intensity boundary as a property of the induced Mueller action. -/
theorem FiniteOperationallyPhysical.act_trace_nonincreasing_pure
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (ψ : JonesVec) :
    MuellerEnsemble.coherencyIntensity (M.act ψ.toStokes).toCoherency ≤
      MuellerEnsemble.coherencyIntensity ψ.toStokes.toCoherency := by
  rcases hM with ⟨witness⟩
  exact witness.act_trace_nonincreasing_pure ψ

end MuellerEnsemble

end LeanPolar
