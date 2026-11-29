module

public import LeanPolar.Mueller.FiniteReduction
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Arbitrary finite weighted Jones ensembles

The four-term JonesEnsemble API is the normal form for the repository's
4 × 4 covariance coordinates, but an operational model may start with any
finite number of Jones members and nonnegative weights. This file supplies
that interface. We first absorb each weight into the corresponding Jones
operator by a complex square root, then use the existing covariance
factorization to obtain a four-term representative.

The result is scoped to the convention-fixed covariance-PSD cone. It does
not add passivity, reciprocity, gain bounds, dispersive laws, or realization
by a particular laboratory instrument.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

abbrev FiniteEnsembleWeights (r : ℕ) := Fin r → ℝ

noncomputable def weightedKrausAct {r : ℕ}
    (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (C : Coherency) : Coherency :=
  ∑ i, (w i) • JonesMat.actCoherency (K i) C

noncomputable def weightedGenericInducedMueller {r : ℕ}
    (w : FiniteEnsembleWeights r) (K : KrausFamily r) : MuellerMatrix :=
  ∑ i, (w i) • LeanPolar.inducedMueller (K i)

private theorem MuellerMatrix.act_smul_left_finite (a : ℝ) (M : MuellerMatrix)
    (s : Stokes) :
    (a • M).act s = a • M.act s := by
  apply Stokes.coordinates.injective
  funext j
  fin_cases j
  all_goals
    simp [MuellerMatrix.act, Stokes.coordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Equiv.smul_def] <;>
    ring

private theorem MuellerMatrix.act_sum_finite {r : ℕ}
    (M : Fin r → MuellerMatrix) (s : Stokes) :
    (∑ i, M i).act s = ∑ i, (M i).act s := by
  apply Stokes.coordinates.injective
  change Stokes.coordinatesLinear (((∑ i, M i).act s)) =
    Stokes.coordinatesLinear (∑ i, (M i).act s)
  simp only [map_sum]
  funext j
  fin_cases j
  all_goals
    simp [MuellerMatrix.act, Stokes.coordinates, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Fin.sum_univ_succ, Equiv.add_def, Equiv.smul_def,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private theorem toCoherency_actStokes_finite (J : JonesMat) (s : Stokes) :
    (JonesMat.actStokes J s).toCoherency =
      JonesMat.actCoherency J s.toCoherency := by
  unfold JonesMat.actStokes
  rw [Coherency.toCoherency_toStokes]
  exact JonesMat.actCoherency_isHermitian J s.toCoherency
    (Stokes.toCoherency_isHermitian s)
theorem weightedGenericInducedMueller_act_toCoherency
    {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r) (s : Stokes) :
    ((weightedGenericInducedMueller w K).act s).toCoherency =
      weightedKrausAct w K s.toCoherency := by
  rw [weightedGenericInducedMueller, MuellerMatrix.act_sum_finite]
  simp_rw [MuellerMatrix.act_smul_left_finite, LeanPolar.inducedMueller_act]
  change
    Stokes.toCoherencyLinear
      (∑ i, (w i) • JonesMat.actStokes (K i) s) =
      weightedKrausAct w K s.toCoherency
  rw [map_sum]
  simp_rw [map_smul, Stokes.toCoherencyLinear_apply,
    toCoherency_actStokes_finite]
  rfl

noncomputable def sqrtWeightedKraus {r : ℕ}
    (w : FiniteEnsembleWeights r) (K : KrausFamily r) : KrausFamily r :=
  fun i => (Real.sqrt (w i) : ℂ) • K i

theorem actCoherency_sqrtWeightedKraus
    {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (C : Coherency) (hw : ∀ i, 0 ≤ w i) :
    krausAct (sqrtWeightedKraus w K) C =
      weightedKrausAct w K C := by
  unfold krausAct weightedKrausAct sqrtWeightedKraus
  apply Finset.sum_congr rfl
  intro i hi
  unfold JonesMat.actCoherency
  rw [Matrix.conjTranspose_smul]
  have hscalar :
      (Real.sqrt (w i) : ℂ) * star (Real.sqrt (w i) : ℂ) =
        (w i : ℂ) := by
    have hstar :
        star (Real.sqrt (w i) : ℂ) = (Real.sqrt (w i) : ℂ) := by
      simp
    rw [hstar, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw i)]
  calc
    ((Real.sqrt (w i) : ℂ) • K i) * C *
          (star (Real.sqrt (w i) : ℂ) • (K i).conjTranspose) =
        (Real.sqrt (w i) : ℂ) •
          (star (Real.sqrt (w i) : ℂ) •
            ((K i) * C * (K i).conjTranspose)) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
    _ = ((w i : ℝ) : ℂ) • ((K i) * C * (K i).conjTranspose) := by
      rw [smul_smul, hscalar]
    _ = (w i) • JonesMat.actCoherency (K i) C := by
      rfl

theorem sqrtWeightedKraus_genericInducedMueller_eq_weighted
    {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (hw : ∀ i, 0 ≤ w i) :
    genericInducedMueller (sqrtWeightedKraus w K) =
      weightedGenericInducedMueller w K := by
  apply MuellerMatrix.ext_act
  intro s
  have hcoh :
      ((genericInducedMueller (sqrtWeightedKraus w K)).act s).toCoherency =
        ((weightedGenericInducedMueller w K).act s).toCoherency := by
    calc
      ((genericInducedMueller (sqrtWeightedKraus w K)).act s).toCoherency =
          krausAct (sqrtWeightedKraus w K) s.toCoherency :=
        genericInducedMueller_act_toCoherency (sqrtWeightedKraus w K) s
      _ = weightedKrausAct w K s.toCoherency :=
        actCoherency_sqrtWeightedKraus w K s.toCoherency hw
      _ = ((weightedGenericInducedMueller w K).act s).toCoherency :=
        (weightedGenericInducedMueller_act_toCoherency w K s).symm
  have hstates := congrArg Coherency.toStokes hcoh
  simpa only [Coherency.toStokes_toCoherency] using hstates

theorem weightedGenericInducedMueller_covarianceAdmissible
    {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedGenericInducedMueller w K).CovarianceAdmissible := by
  rw [← sqrtWeightedKraus_genericInducedMueller_eq_weighted w K hw]
  exact genericInducedMueller_covarianceAdmissible _

/-- Any finite nonnegative weighted ensemble has one unweighted four-term
representative that preserves the matrix and the action on every Stokes input.
No normalization of the sum of the weights is assumed. -/
theorem weightedGenericInducedMueller_four_term_reduction
    {r : ℕ} (w : FiniteEnsembleWeights r) (K : KrausFamily r)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = weightedGenericInducedMueller w K ∧
      ∀ s : Stokes,
        krausAct K4 s.toCoherency = weightedKrausAct w K s.toCoherency := by
  obtain ⟨K4, hK4⟩ :=
    genericInducedMueller_four_term_reduction (sqrtWeightedKraus w K)
  have hmatrix : genericInducedMueller K4 = weightedGenericInducedMueller w K :=
    hK4.trans (sqrtWeightedKraus_genericInducedMueller_eq_weighted w K hw)
  refine ⟨K4, hmatrix, ?_⟩
  intro s
  calc
    krausAct K4 s.toCoherency =
        ((genericInducedMueller K4).act s).toCoherency :=
      (genericInducedMueller_act_toCoherency K4 s).symm
    _ = ((weightedGenericInducedMueller w K).act s).toCoherency := by
      rw [hmatrix]
    _ = weightedKrausAct w K s.toCoherency :=
      weightedGenericInducedMueller_act_toCoherency w K s

theorem unitWeights_weightedGenericInducedMueller
    {r : ℕ} (K : KrausFamily r) :
    weightedGenericInducedMueller (fun _ => 1) K =
      genericInducedMueller K := by
  unfold weightedGenericInducedMueller genericInducedMueller
  simp

theorem covarianceAdmissible_iff_exists_weighted_finite_ensemble
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (r : ℕ) (w : FiniteEnsembleWeights r) (K : KrausFamily r),
        (∀ i, 0 ≤ w i) ∧
          weightedGenericInducedMueller w K = M := by
  constructor
  · intro hM
    obtain ⟨K, hK⟩ := exists_ensemble_of_covarianceAdmissible M hM
    refine ⟨4, (fun _ => 1), K, ?_, ?_⟩
    · intro i
      norm_num
    · rw [unitWeights_weightedGenericInducedMueller]
      exact hK
  · rintro ⟨r, w, K, hw, hK⟩
    rw [← hK]
    exact weightedGenericInducedMueller_covarianceAdmissible w K hw

theorem covarianceAdmissible_iff_exists_weighted_finite_ensemble_action
    (M : MuellerMatrix) :
    M.CovarianceAdmissible ↔
      ∃ (r : ℕ) (w : FiniteEnsembleWeights r) (K : KrausFamily r),
        (∀ i, 0 ≤ w i) ∧
          weightedGenericInducedMueller w K = M ∧
          ∀ s : Stokes,
            (M.act s).toCoherency =
              weightedKrausAct w K s.toCoherency := by
  constructor
  · intro hM
    obtain ⟨r, w, K, hw, hK⟩ :=
      covarianceAdmissible_iff_exists_weighted_finite_ensemble M |>.mp hM
    refine ⟨r, w, K, hw, hK, ?_⟩
    intro s
    rw [← hK]
    exact weightedGenericInducedMueller_act_toCoherency w K s
  · rintro ⟨r, w, K, hw, hK, _haction⟩
    exact covarianceAdmissible_iff_exists_weighted_finite_ensemble M |>.mpr
      ⟨r, w, K, hw, hK⟩

end MuellerEnsemble
end LeanPolar
