module

public import LeanPolar.Mueller.TraceGain
import Mathlib.Analysis.Matrix.Order

/-!
# A layered finite operational notion of Mueller physicality

The covariance-PSD predicate is a useful coordinate cone, but by itself it
does not state loss, gain, or a laboratory implementation.  This module
bundles a finite operational witness: a sub-normalized non-coherent mixture of
passive Jones elements.  The resulting theorems separate three consequences
that are often conflated:

* covariance-PSD admissibility;
* complete positivity of the weighted Kraus action at every finite auxiliary
  dimension;
* trace/intensity non-increase for pure coherency inputs.

This is a complete characterization only for the declared finite passive-Jones
operational model.  It is not a theorem that every physically realizable
Mueller matrix in every optical setting has this finite representation.
-/

@[expose] public section

namespace LeanPolar

open scoped MatrixOrder
open scoped ComplexOrder

namespace MuellerEnsemble

/-! ## Weighted Kraus action -/

noncomputable def weightedKrausExtension (w : EnsembleWeights)
    (K : JonesEnsemble) (n : ℕ)
    (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  ∑ i, (w i) •
    (krausLift (K i) n * C * (krausLift (K i) n).conjTranspose)

def WeightedKrausCompletelyPositive
    (w : EnsembleWeights) (K : JonesEnsemble) : Prop :=
  ∀ (n : ℕ) (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
    C.PosSemidef → (weightedKrausExtension w K n C).PosSemidef

theorem weightedKrausCompletelyPositive
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    WeightedKrausCompletelyPositive w K := by
  intro n C hC
  unfold weightedKrausExtension
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    (hC.mul_mul_conjTranspose_same (krausLift (K i) n)).smul (hw i))

/-! ## Finite passive-Jones operational witnesses -/

structure FiniteOperationalWitness (M : MuellerMatrix) : Type where
  weights : EnsembleWeights
  ensemble : JonesEnsemble
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_subnormalized : (∑ i, weights i) ≤ 1
  passive : IsPassiveEnsemble ensemble
  representation : M = weightedInducedMueller weights ensemble

def FiniteOperationallyPhysical (M : MuellerMatrix) : Prop :=
  Nonempty (FiniteOperationalWitness M)

theorem FiniteOperationalWitness.covarianceAdmissible
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M) :
    M.CovarianceAdmissible := by
  rw [witness.representation]
  exact weightedInducedMueller_covarianceAdmissible
    witness.weights witness.ensemble witness.weights_nonneg

theorem FiniteOperationalWitness.completelyPositive
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M) :
    WeightedKrausCompletelyPositive witness.weights witness.ensemble :=
  weightedKrausCompletelyPositive witness.weights witness.ensemble
    witness.weights_nonneg

theorem FiniteOperationalWitness.trace_nonincreasing
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M)
    (ψ : JonesVec) :
    coherencyIntensity
        (weightedActCoherency witness.weights witness.ensemble ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency :=
  weightedActCoherency_trace_pure_le witness.weights witness.ensemble ψ
    witness.weights_nonneg witness.weights_subnormalized witness.passive

theorem FiniteOperationallyPhysical.covarianceAdmissible
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    M.CovarianceAdmissible := by
  rcases hM with ⟨witness⟩
  exact witness.covarianceAdmissible

theorem FiniteOperationallyPhysical.completelyPositive
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    ∃ w K, WeightedKrausCompletelyPositive w K := by
  rcases hM with ⟨witness⟩
  exact ⟨witness.weights, witness.ensemble, witness.completelyPositive⟩

theorem FiniteOperationallyPhysical.trace_nonincreasing
    {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (ψ : JonesVec) :
    ∃ w K,
      coherencyIntensity
          (weightedActCoherency w K ψ.toCoherency) ≤
        coherencyIntensity ψ.toCoherency := by
  rcases hM with ⟨witness⟩
  exact ⟨witness.weights, witness.ensemble,
    witness.trace_nonincreasing ψ⟩

end MuellerEnsemble

end LeanPolar
