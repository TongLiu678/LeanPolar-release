module

public import LeanPolar.Mueller.KrausChannel
public import LeanPolar.Mueller.ChoiBridge
public import LeanPolar.Mueller.PhysicalityLayers
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Matrix.Order

/-!
# Explicit reverse witnesses for the covariance--Jones bridge

`CovarianceAdmissible` is a positive-semidefinite predicate on the
convention-fixed Mueller covariance matrix.  The existing ensemble theorem
proves the converse existentially.  This module packages the factor itself
as a reusable certificate object, so downstream code can carry a concrete
four-column factor and decode it into four Jones operators without repeating
the PSD-to-factor argument.

The factor witness is intentionally narrower than a laboratory realization:
it certifies covariance representability and the associated finite Kraus
image, but it does not add passivity, reciprocity, gain bounds, or a claim
about arbitrary physical Mueller instruments.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-! ## Factor witnesses -/

/-- A concrete Gram factor for the covariance of a Mueller matrix. -/
structure CovarianceFactorWitness (M : MuellerMatrix) where
  factor : ComplexMatrix4
  factorization :
    muellerToCoherency M =
      (1 / 2 : ℝ) • (factor * factor.conjTranspose)

/-- Decode the four columns of a covariance factor as a finite Jones family. -/
noncomputable def CovarianceFactorWitness.toEnsemble
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) : JonesEnsemble :=
  ensembleFromFactor w.factor

/-! ## Exact factor-to-ensemble reconstruction -/

set_option maxHeartbeats 3000000 in
/-- The canonical ensemble decoded from a factor reconstructs the original
Mueller matrix exactly.  The proof is the finite-column Gram identity, not a
numerical approximation. -/
theorem inducedMueller_toEnsemble_eq
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    inducedMueller w.toEnsemble = M := by
  apply muellerToCoherency_injective
  rw [covariance_eq_sum_scaled_gram, w.factorization]
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    simp [CovarianceFactorWitness.toEnsemble, ensembleFromFactor,
      columnVector, rowMajorUnvectorized, JonesMat.rowMajorVectorized,
      Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose,
      Fin.sum_univ_succ] <;>
      ring

/-- Every admissible covariance has a concrete factor witness. -/
noncomputable def CovarianceFactorWitness.ofAdmissible
    (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    CovarianceFactorWitness M := by
  classical
  let hfactor :=
    exists_scaled_conjTranspose_factor (muellerToCoherency M) hM
  exact
    { factor := Classical.choose hfactor
      factorization := Classical.choose_spec hfactor }

/-- The reverse bridge exposes both pieces of data used in the
construction: a four-column Gram factor and the decoded four-term Jones
ensemble.  This is the compact factor-to-ensemble interface for downstream
certificates; the reverse implication is only the declared covariance-PSD
cone, not full laboratory Mueller physicality. -/
theorem covarianceAdmissible_iff_exists_factor_ensemble
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ V : ComplexMatrix4,
        muellerToCoherency M =
            (1 / 2 : ℝ) • (V * V.conjTranspose) ∧
          inducedMueller (ensembleFromFactor V) = M := by
  constructor
  · intro hM
    let witness := CovarianceFactorWitness.ofAdmissible M hM
    refine ⟨witness.factor, witness.factorization, ?_⟩
    exact inducedMueller_toEnsemble_eq witness
  · rintro ⟨V, hfactor, _hensemble⟩
    rw [MuellerMatrix.CovarianceAdmissible, hfactor]
    have hgram : (V * V.conjTranspose).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose V
    exact hgram.smul (by positivity)

theorem covarianceFactorWitness_iff_covarianceAdmissible
    (M : MuellerMatrix) :
    Nonempty (CovarianceFactorWitness M) ↔ M.CovarianceAdmissible := by
  constructor
  · rintro ⟨w⟩
    rw [MuellerMatrix.CovarianceAdmissible, w.factorization]
    have hgram : (w.factor * w.factor.conjTranspose).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose w.factor
    exact hgram.smul (by positivity)
  · intro hM
    exact ⟨CovarianceFactorWitness.ofAdmissible M hM⟩

/-- The reverse bridge in witness form: an admissible covariance produces a
four-term Jones representation and therefore an arbitrary-cardinality Kraus
representation. -/
theorem covarianceFactorWitness_toKraus
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    KrausMuellerRepresentable M := by
  refine ⟨4, w.toEnsemble, ?_⟩
  exact inducedMueller_toEnsemble_eq w

/-- A factor witness also discharges the covariance predicate directly.  This
is the projection used when a downstream certificate carries the factor but
 does not need to unpack the four Jones columns. -/
theorem CovarianceFactorWitness.covarianceAdmissible
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    M.CovarianceAdmissible := by
  exact (covarianceFactorWitness_iff_covarianceAdmissible M).1 ⟨w⟩

/-- The reverse bridge is an equality of actions, not only an equality of
Mueller coordinate matrices.  The decoded four Jones operators implement
 the original covariance-admissible map on every Stokes input. -/
theorem covarianceFactorWitness_act_toCoherency
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) (s : Stokes) :
    (M.act s).toCoherency =
      krausAct w.toEnsemble s.toCoherency := by
  have hM : genericInducedMueller w.toEnsemble = M := by
    change inducedMueller w.toEnsemble = M
    exact inducedMueller_toEnsemble_eq w
  simpa only [hM] using
    (genericInducedMueller_act_toCoherency w.toEnsemble s)

/-- The decoded factor is a complete-positivity witness at every finite
auxiliary dimension.  This is the channel-level content of the reverse
covariance representation. -/
theorem covarianceFactorWitness_completelyPositive
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    GeneralKrausCompletelyPositive w.toEnsemble := by
  exact generalKrausCompletelyPositive w.toEnsemble

/-- Unit weights recover the unweighted four-term Mueller ensemble. -/
theorem unitWeights_weightedInducedMueller (K : JonesEnsemble) :
    weightedInducedMueller (fun _ => 1) K = inducedMueller K := by
  unfold weightedInducedMueller inducedMueller
  simp

/-- The factor witness can also be viewed as a Choi-style covariance witness.
The weights are deliberately all one: this theorem gives the algebraic
covariance/CP representation and makes no sub-normalized or passive claim. -/
theorem covarianceFactorWitness_weightedChoi_representation
    {M : MuellerMatrix} (w : CovarianceFactorWitness M) :
    ∃ weights K,
      (∀ i, 0 ≤ weights i) ∧
        muellerToCoherency M = weightedEnsembleChoi weights K := by
  refine ⟨(fun _ => 1), w.toEnsemble, ?_, ?_⟩
  · intro i
    norm_num
  · calc
      muellerToCoherency M =
          muellerToCoherency (inducedMueller w.toEnsemble) := by
        rw [inducedMueller_toEnsemble_eq w]
      _ = muellerToCoherency
          (weightedInducedMueller (fun _ => 1) w.toEnsemble) := by
        rw [unitWeights_weightedInducedMueller]
      _ = weightedEnsembleChoi (fun _ => 1) w.toEnsemble :=
        muellerToCoherency_weightedInducedMueller_eq_weightedEnsembleChoi
          (fun _ => 1) w.toEnsemble


/-- Direct reverse characterization through the named weighted Choi witness.
The nonnegative weights are part of the witness, while passivity and
subnormalization remain separate operational predicates. -/
theorem weightedChoiRepresentable_iff_covarianceAdmissible
    (M : MuellerMatrix) :
    (∃ w K,
      (∀ i, 0 ≤ w i) ∧
        muellerToCoherency M = weightedEnsembleChoi w K) ↔
      M.CovarianceAdmissible := by
  constructor
  · rintro ⟨w, K, hw, hM⟩
    rw [MuellerMatrix.CovarianceAdmissible, hM]
    exact weightedEnsembleChoi_posSemidef w K hw
  · intro hM
    let witness :=
      CovarianceFactorWitness.ofAdmissible M hM
    obtain ⟨w, K, hw, hchoi⟩ :=
      covarianceFactorWitness_weightedChoi_representation witness
    exact ⟨w, K, hw, hchoi⟩
/-- The reverse bridge can be stated at the action level.  A covariance-PSD
Mueller matrix is exactly one whose Stokes action agrees, after conversion to
coherency, with a four-term Jones/Kraus action.  The equality component is
important: PSD of the covariance witness alone would not identify the
Mueller coordinates or its action.
-/
theorem covarianceAdmissible_iff_exists_four_term_kraus_action
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ K : KrausFamily 4,
        genericInducedMueller K = M ∧
          ∀ s : Stokes,
            (M.act s).toCoherency =
              krausAct K s.toCoherency := by
  constructor
  · intro hM
    let w := CovarianceFactorWitness.ofAdmissible M hM
    refine ⟨w.toEnsemble, ?_, ?_⟩
    · change inducedMueller w.toEnsemble = M
      exact inducedMueller_toEnsemble_eq w
    · intro s
      exact covarianceFactorWitness_act_toCoherency w s
  · rintro ⟨K, hK, _haction⟩
    rw [← hK]
    exact genericInducedMueller_covarianceAdmissible K


/-- Every covariance-admissible Mueller matrix has a four-term Jones/Kraus
representation whose action is completely positive.  The cardinality bound
comes from the four complex covariance coordinates, while zero columns cover
lower-rank cases without a separate branch. -/
theorem exists_four_term_kraus_of_covarianceAdmissible
    (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ K : KrausFamily 4,
      genericInducedMueller K = M ∧
        GeneralKrausCompletelyPositive K := by
  let w := CovarianceFactorWitness.ofAdmissible M hM
  refine ⟨w.toEnsemble, ?_, ?_⟩
  · change inducedMueller w.toEnsemble = M
    exact inducedMueller_toEnsemble_eq w
  · exact covarianceFactorWitness_completelyPositive w

/-! ## Forward direction and exact image theorem -/

theorem ensemble_covarianceFactorWitness
    (K : JonesEnsemble) :
    Nonempty (CovarianceFactorWitness (inducedMueller K)) := by
  let V : ComplexMatrix4 :=
    fun row column => JonesMat.rowMajorVectorized (K column) row 0
  refine ⟨⟨V, ?_⟩⟩
  rw [covariance_eq_sum_scaled_gram]
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    simp [V, JonesMat.rowMajorVectorized, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_succ] <;>
      ring

/-- The factor-witness formulation is exactly equivalent to the declared
covariance cone. -/
theorem covarianceFactorWitness_iff_covarianceRepresentable
    (M : MuellerMatrix) :
    Nonempty (CovarianceFactorWitness M) ↔
      CovarianceRepresentable M := by
  rw [covarianceFactorWitness_iff_covarianceAdmissible,
    covarianceRepresentable_iff_covarianceAdmissible]


/-- Exact coordinate-level reverse bridge for a nonnegative weighted finite
Jones ensemble.  The forward witness uses unit weights, so every
CovarianceAdmissible matrix has a four-term weighted representation; the
reverse direction is the PSD Choi sum theorem. -/
theorem covarianceAdmissible_iff_exists_weighted_ensemble
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (w : EnsembleWeights) (K : JonesEnsemble),
        (∀ i, 0 ≤ w i) ∧
          weightedInducedMueller w K = M := by
  constructor
  · intro hM
    let witness := CovarianceFactorWitness.ofAdmissible M hM
    refine ⟨(fun _ => 1), witness.toEnsemble, ?_, ?_⟩
    · intro i
      norm_num
    · rw [unitWeights_weightedInducedMueller]
      exact inducedMueller_toEnsemble_eq witness
  · rintro ⟨w, K, hw, hK⟩
    rw [← hK]
    exact weightedInducedMueller_covarianceAdmissible w K hw

/-- The weighted reverse bridge also identifies the coherency action on every
Stokes input.  This separates the coordinate equality from the action
equality, so callers can use either representation without an implicit
change of semantics. -/
theorem covarianceAdmissible_iff_exists_weighted_ensemble_action
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (w : EnsembleWeights) (K : JonesEnsemble),
        (∀ i, 0 ≤ w i) ∧
          weightedInducedMueller w K = M ∧
          ∀ s : Stokes,
            (M.act s).toCoherency =
              weightedActCoherency w K s.toCoherency := by
  constructor
  · intro hM
    obtain ⟨w, K, hw, hK⟩ :=
      covarianceAdmissible_iff_exists_weighted_ensemble M |>.mp hM
    refine ⟨w, K, hw, hK, ?_⟩
    intro s
    rw [← hK]
    exact weightedInducedMueller_act_toCoherency w K s
  · rintro ⟨w, K, hw, hK, _haction⟩
    exact covarianceAdmissible_iff_exists_weighted_ensemble M |>.mpr
      ⟨w, K, hw, hK⟩

end MuellerEnsemble
end LeanPolar
