module

public import LeanPolar.Mueller.OperationalAction
public import LeanPolar.Mueller.MixedTraceGain
import Mathlib.Analysis.Matrix.Order

/-!
# Representation-bound operational API

The witness structure already stores the equation identifying a Mueller
matrix with its finite Jones ensemble.  These two convenience theorems expose
that equation together with the consequences, so downstream users cannot
accidentally use an unbound existential `∃ w K, ...` as a property of `M`.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- A finite operationally physical Mueller matrix comes with a Jones
representation whose coherency action is completely positive. -/
theorem FiniteOperationallyPhysical.exists_representation_and_completelyPositive
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    ∃ w K,
      M = weightedInducedMueller w K ∧
        WeightedKrausCompletelyPositive w K := by
  rcases hM with ⟨witness⟩
  exact ⟨witness.weights, witness.ensemble, witness.representation,
    witness.completelyPositive⟩

/-- A finite passive operational witness exposes the representation of `M` and
the corresponding pure-state trace bound in one proposition. -/
theorem FiniteOperationallyPhysical.exists_representation_and_trace_bound
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (ψ : JonesVec) :
    ∃ w K,
      M = weightedInducedMueller w K ∧
        coherencyIntensity
            (weightedActCoherency w K ψ.toCoherency) ≤
          coherencyIntensity ψ.toCoherency := by
  rcases hM with ⟨witness⟩
  exact ⟨witness.weights, witness.ensemble, witness.representation,
    witness.trace_nonincreasing ψ⟩

/-- A finite passive operational witness is trace-nonincreasing for every
positive-semidefinite coherency input, not only for rank-one Jones states.
The right-hand side is kept in coherency coordinates so this theorem can be
used directly by mixed-state Mueller and certificate clients. -/
theorem FiniteOperationalWitness.act_trace_nonincreasing_mixed
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C := by
  rw [witness.representation, weightedInducedMueller_act_toCoherency]
  rw [Coherency.toCoherency_toStokes C hC.isHermitian]
  exact weightedActCoherency_trace_posSemidef_le witness.weights
    witness.ensemble C hC witness.weights_nonneg witness.weights_subnormalized
    witness.passive

/-- Existential form of the mixed-state trace guarantee. -/
theorem FiniteOperationallyPhysical.act_trace_nonincreasing_mixed
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C := by
  rcases hM with ⟨witness⟩
  exact witness.act_trace_nonincreasing_mixed C hC

/-- In Stokes coordinates, the mixed-state trace bound is exactly the
non-increase of the total-intensity coordinate `S₀` on every physical input. -/
theorem FiniteOperationalWitness.act_s0_le
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 := by
  have hC : s.toCoherency.PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s).2 hs
  have htrace := witness.act_trace_nonincreasing_mixed s.toCoherency hC
  rw [Coherency.toStokes_toCoherency s] at htrace
  simpa [coherencyIntensity, Stokes.toCoherency_trace] using htrace

/-- Existential form of the total-intensity monotonicity theorem. -/
theorem FiniteOperationallyPhysical.act_s0_le
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 := by
  rcases hM with ⟨witness⟩
  exact witness.act_s0_le s hs

end MuellerEnsemble
end LeanPolar
