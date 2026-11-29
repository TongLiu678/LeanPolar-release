module

public import LeanPolar.Mueller.CompletePositivity
import Mathlib.Analysis.Matrix.Order

/-!
# Representation-independent finite Kraus channels

The fixed four-term Jones-ensemble API is convenient for the `4 × 4`
Mueller covariance coordinates.  This file adds the underlying channel layer
with an arbitrary finite Kraus cardinality.  It separates the mathematical
statement "a coherency map is completely positive" from the particular
four-term coordinate encoding used by the Mueller bridge.

This is still a finite-dimensional algebraic layer.  It does not claim that a
laboratory Mueller matrix is determined by complete positivity alone; trace,
passivity, reciprocity, and device realization remain separate predicates.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

abbrev KrausFamily (r : ℕ) := Fin r → JonesMat

noncomputable def krausAct {r : ℕ}
    (K : KrausFamily r) (C : Coherency) : Coherency :=
  ∑ i, JonesMat.actCoherency (K i) C

noncomputable def genericKrausExtension {r : ℕ}
    (K : KrausFamily r) (n : ℕ)
    (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  ∑ i, krausLift (K i) n * C * (krausLift (K i) n).conjTranspose

def GeneralKrausCompletelyPositive {r : ℕ} (K : KrausFamily r) : Prop :=
  ∀ (n : ℕ) (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
    C.PosSemidef → (genericKrausExtension K n C).PosSemidef

theorem krausAct_posSemidef {r : ℕ} (K : KrausFamily r)
    (C : Coherency) (hC : C.PosSemidef) :
    (krausAct K C).PosSemidef := by
  unfold krausAct
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    JonesMat.actCoherency_posSemidef (K i) C hC)

theorem genericKrausExtension_posSemidef {r : ℕ} (K : KrausFamily r)
    (n : ℕ) (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)
    (hC : C.PosSemidef) :
    (genericKrausExtension K n C).PosSemidef := by
  unfold genericKrausExtension
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    hC.mul_mul_conjTranspose_same (krausLift (K i) n))

theorem generalKrausCompletelyPositive {r : ℕ} (K : KrausFamily r) :
    GeneralKrausCompletelyPositive K := by
  intro n C hC
  exact genericKrausExtension_posSemidef K n C hC

theorem fourTermKrausAct_eq_actCoherency (K : JonesEnsemble) (C : Coherency) :
    krausAct K C = MuellerEnsemble.actCoherency K C := by
  rfl

/-! ## The arbitrary-cardinality Mueller image -/

noncomputable def genericInducedMueller {r : ℕ}
    (K : KrausFamily r) : MuellerMatrix :=
  ∑ i, LeanPolar.inducedMueller (K i)

theorem muellerToCoherency_genericInducedMueller_eq
    {r : ℕ} (K : KrausFamily r) :
    muellerToCoherency (genericInducedMueller K) =
      ∑ i, (1 / 2 : ℝ) •
        (JonesMat.rowMajorVectorized (K i) *
          (JonesMat.rowMajorVectorized (K i)).conjTranspose) := by
  change muellerToCoherencyLinear
      (∑ i, LeanPolar.inducedMueller (K i)) = _
  rw [map_sum]
  simp_rw [muellerToCoherencyLinear_apply,
    muellerToCoherency_inducedMueller_eq_scaled_gram]

theorem genericInducedMueller_covarianceAdmissible
    {r : ℕ} (K : KrausFamily r) :
    (genericInducedMueller K).CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    muellerToCoherency_genericInducedMueller_eq]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => by
    have hgram :
        (JonesMat.rowMajorVectorized (K i) *
          (JonesMat.rowMajorVectorized (K i)).conjTranspose).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose
        (JonesMat.rowMajorVectorized (K i))
    exact hgram.smul (by positivity))

/-- Mueller matrices admitting a finite Jones/Kraus image with arbitrary
cardinality.  This is the channel-level representation predicate; it is kept
separate from passivity and from the fixed four-term covariance API. -/
def KrausMuellerRepresentable (M : MuellerMatrix) : Prop :=
  ∃ (r : ℕ) (K : KrausFamily r), genericInducedMueller K = M

private theorem genericMueller_act_sum {r : ℕ}
    (M : Fin r → MuellerMatrix) (s : Stokes) :
    (∑ i, M i).act s = ∑ i, (M i).act s := by
  apply Stokes.coordinates.injective
  change Stokes.coordinatesLinear ((∑ i, M i).act s) =
    Stokes.coordinatesLinear (∑ i, (M i).act s)
  rw [map_sum]
  funext j
  fin_cases j
  all_goals
    simp [MuellerMatrix.act, Stokes.coordinates, Matrix.mulVec, dotProduct,
      Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    try ring

private theorem toCoherency_actStokes_generic (J : JonesMat) (s : Stokes) :
    (JonesMat.actStokes J s).toCoherency =
      JonesMat.actCoherency J s.toCoherency := by
  unfold JonesMat.actStokes
  rw [Coherency.toCoherency_toStokes]
  exact JonesMat.actCoherency_isHermitian J s.toCoherency
    (Stokes.toCoherency_isHermitian s)

theorem genericInducedMueller_act_toCoherency
    {r : ℕ} (K : KrausFamily r) (s : Stokes) :
    ((genericInducedMueller K).act s).toCoherency =
      krausAct K s.toCoherency := by
  rw [genericInducedMueller, genericMueller_act_sum]
  simp_rw [LeanPolar.inducedMueller_act]
  change
    Stokes.toCoherencyLinear
      (∑ i, JonesMat.actStokes (K i) s) =
      krausAct K s.toCoherency
  rw [map_sum]
  simp_rw [Stokes.toCoherencyLinear_apply,
    toCoherency_actStokes_generic]
  rfl

theorem KrausMuellerRepresentable.covarianceAdmissible
    {M : MuellerMatrix} (hM : KrausMuellerRepresentable M) :
    M.CovarianceAdmissible := by
  rcases hM with ⟨r, K, hK⟩
  rw [← hK]
  exact genericInducedMueller_covarianceAdmissible K

/-- Every matrix in the repository's covariance cone also has a finite
Jones/Kraus image.  The converse uses the existing four-term factorization;
the arbitrary-cardinality interface therefore exposes an exact image theorem
without silently adding passivity or laboratory-device constraints. -/
theorem krausMuellerRepresentable_of_covarianceAdmissible
    {M : MuellerMatrix} (hM : M.CovarianceAdmissible) :
    KrausMuellerRepresentable M := by
  obtain ⟨K, hK⟩ := exists_ensemble_of_covarianceAdmissible M hM
  refine ⟨4, K, ?_⟩
  change inducedMueller K = M
  exact hK

/-- Exact equivalence between the convention-fixed covariance cone and the
finite Kraus/Jones image.  This is a representation theorem for the declared
Mueller coordinates, not a claim of complete laboratory physicality. -/
theorem krausMuellerRepresentable_iff_covarianceAdmissible
    (M : MuellerMatrix) :
    KrausMuellerRepresentable M ↔ M.CovarianceAdmissible := by
  constructor
  · exact KrausMuellerRepresentable.covarianceAdmissible
  · exact krausMuellerRepresentable_of_covarianceAdmissible

theorem KrausMuellerRepresentable.completelyPositive
    {M : MuellerMatrix} (hM : KrausMuellerRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r),
      GeneralKrausCompletelyPositive K := by
  rcases hM with ⟨r, K, hK⟩
  exact ⟨r, K, generalKrausCompletelyPositive K⟩

end MuellerEnsemble
end LeanPolar
