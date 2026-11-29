module

public import LeanPolar.Mueller.CovarianceJonesWitness
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square-root normalization of finite weighted Jones ensembles

A nonnegative finite ensemble weight can be absorbed into the Jones
operator by a square root.  This turns the weighted covariance/Choi sum into
an unweighted four-term Jones ensemble without changing either the Mueller
action or the coherency action.  The result strengthens the reverse bridge:
weights are a representation choice for the covariance cone, not an
additional coordinate degree of freedom.

This remains inside LeanPolar's covariance/CP semantics.  It does not claim
that the normalized operators are passive unless separate hypotheses establish
that fact.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- Absorb nonnegative ensemble weights into the Jones operators. -/
noncomputable def sqrtWeightedEnsemble
    (w : EnsembleWeights) (K : JonesEnsemble) : JonesEnsemble :=
  fun i => (Real.sqrt (w i) : ℂ) • K i

/-- A real square-root scaling of one Jones member turns its coherency action
into the corresponding real-weighted action. -/
theorem actCoherency_sqrtWeighted
    (w : EnsembleWeights) (i : Fin 4) (J : JonesMat) (C : Coherency)
    (hw : 0 ≤ w i) :
    JonesMat.actCoherency ((Real.sqrt (w i) : ℂ) • J) C =
      (w i) • JonesMat.actCoherency J C := by
  unfold JonesMat.actCoherency
  rw [Matrix.conjTranspose_smul]
  have hscalar :
      (Real.sqrt (w i) : ℂ) * star (Real.sqrt (w i) : ℂ) =
        (w i : ℂ) := by
    have hstar :
        star (Real.sqrt (w i) : ℂ) = (Real.sqrt (w i) : ℂ) := by
      simp
    rw [hstar, ← Complex.ofReal_mul, Real.mul_self_sqrt hw]
  calc
    ((Real.sqrt (w i) : ℂ) • J) * C *
          (star (Real.sqrt (w i) : ℂ) • J.conjTranspose) =
        (Real.sqrt (w i) : ℂ) •
          (star (Real.sqrt (w i) : ℂ) •
            (J * C * J.conjTranspose)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = ((w i : ℝ) : ℂ) • (J * C * J.conjTranspose) := by
      rw [smul_smul, hscalar]
    _ = (w i) • JonesMat.actCoherency J C := by
      rfl

/-- The square-root-normalized family has the same coherency action as the
original nonnegative weighted family. -/
theorem sqrtWeightedEnsemble_actCoherency_eq_weighted
    (w : EnsembleWeights) (K : JonesEnsemble) (C : Coherency)
    (hw : ∀ i, 0 ≤ w i) :
    krausAct (sqrtWeightedEnsemble w K) C =
      weightedActCoherency w K C := by
  unfold krausAct weightedActCoherency sqrtWeightedEnsemble
  apply Finset.sum_congr rfl
  intro i hi
  exact actCoherency_sqrtWeighted w i (K i) C (hw i)

/-- Absorbing nonnegative weights into square roots preserves the full Mueller
operator, not only its covariance witness. -/
theorem sqrtWeightedEnsemble_inducedMueller_eq_weighted
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    inducedMueller (sqrtWeightedEnsemble w K) =
      weightedInducedMueller w K := by
  apply MuellerMatrix.ext_act
  intro s
  have hcoh :
      ((inducedMueller (sqrtWeightedEnsemble w K)).act s).toCoherency =
        ((weightedInducedMueller w K).act s).toCoherency := by
    change
      ((genericInducedMueller (sqrtWeightedEnsemble w K)).act s).toCoherency =
        ((weightedInducedMueller w K).act s).toCoherency
    calc
      ((genericInducedMueller (sqrtWeightedEnsemble w K)).act s).toCoherency =
          krausAct (sqrtWeightedEnsemble w K) s.toCoherency :=
        genericInducedMueller_act_toCoherency (sqrtWeightedEnsemble w K) s
      _ = weightedActCoherency w K s.toCoherency :=
        sqrtWeightedEnsemble_actCoherency_eq_weighted w K s.toCoherency hw
      _ = ((weightedInducedMueller w K).act s).toCoherency :=
        (weightedInducedMueller_act_toCoherency w K s).symm
  have hstates := congrArg Coherency.toStokes hcoh
  simpa only [Coherency.toStokes_toCoherency] using hstates

/-- Every nonnegative weighted four-term ensemble has an exactly equivalent
unweighted four-term representative. -/
theorem exists_unweighted_four_term_of_weighted
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ K0 : JonesEnsemble,
      inducedMueller K0 = weightedInducedMueller w K ∧
        ∀ C : Coherency,
          krausAct K0 C = weightedActCoherency w K C := by
  refine ⟨sqrtWeightedEnsemble w K, ?_, ?_⟩
  · exact sqrtWeightedEnsemble_inducedMueller_eq_weighted w K hw
  · intro C
    exact sqrtWeightedEnsemble_actCoherency_eq_weighted w K C hw

/-- The covariance cone can therefore be represented with unit weights and
four Jones terms; the weighted witness is normalized by construction. -/
theorem covarianceAdmissible_iff_exists_unit_weight_four_term
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ K : JonesEnsemble,
        inducedMueller K = M := by
  constructor
  · intro hM
    exact exists_ensemble_of_covarianceAdmissible M hM
  · rintro ⟨K, hK⟩
    rw [← hK]
    exact inducedMueller_covarianceAdmissible K

end MuellerEnsemble
end LeanPolar

