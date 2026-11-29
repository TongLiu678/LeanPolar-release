module

public import LeanPolar.Mueller.CovarianceJonesWitness
import Mathlib.Analysis.Matrix.Order

/-!
# Four-term reduction for finite Jones/Kraus ensembles

The covariance coordinate space has complex dimension four.  The arbitrary
cardinality `KrausFamily r` API is useful for channel statements, while the
Mueller covariance map is represented by a `4 × 4` complex Gram matrix.  This
module makes the relationship explicit: every finite Jones/Kraus family has a
four-term Jones family with exactly the same convention-fixed Mueller matrix
and the same coherency action on every Stokes input.

The reduction is obtained from the already proved PSD-to-factor converse; it
does not assert that the four terms are passive, reciprocal, unique, or
realizable by a particular laboratory instrument.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-! ## Cardinality reduction -/

/-- Every arbitrary finite Jones/Kraus family has a four-term representative
in the convention-fixed Mueller covariance image.  Zero columns cover the
lower-rank and zero cases. -/
theorem genericInducedMueller_four_term_reduction
    {r : ℕ} (K : KrausFamily r) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = genericInducedMueller K := by
  have hcov :
      (genericInducedMueller K).CovarianceAdmissible :=
    genericInducedMueller_covarianceAdmissible K
  obtain ⟨K4, hK4⟩ :=
    exists_ensemble_of_covarianceAdmissible
      (genericInducedMueller K) hcov
  refine ⟨K4, ?_⟩
  simpa [genericInducedMueller, inducedMueller] using hK4

/-- The four-term reduction preserves the coherency action, not only the
Mueller coordinate matrix. -/
theorem genericInducedMueller_four_term_reduction_act_toCoherency
    {r : ℕ} (K : KrausFamily r) (s : Stokes) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = genericInducedMueller K ∧
        krausAct K4 s.toCoherency = krausAct K s.toCoherency := by
  obtain ⟨K4, hK4⟩ := genericInducedMueller_four_term_reduction K
  have hK4' : genericInducedMueller K4 = genericInducedMueller K := by
    exact hK4
  refine ⟨K4, hK4', ?_⟩
  calc
    krausAct K4 s.toCoherency =
        ((genericInducedMueller K4).act s).toCoherency := by
      symm
      exact genericInducedMueller_act_toCoherency K4 s
    _ = ((genericInducedMueller K).act s).toCoherency := by
      rw [hK4']
    _ = krausAct K s.toCoherency :=
      genericInducedMueller_act_toCoherency K s

/-! ## The canonical factor witness of an arbitrary family -/

/-- An arbitrary finite family therefore has a concrete four-column covariance
factor witness.  This packages the factor used by the reduction so downstream
certificate code need not reason about the original family cardinality. -/
noncomputable def CovarianceFactorWitness.ofKrausFamily
    {r : ℕ} (K : KrausFamily r) :
    CovarianceFactorWitness (genericInducedMueller K) :=
  CovarianceFactorWitness.ofAdmissible _
    (genericInducedMueller_covarianceAdmissible K)

@[simp]
theorem CovarianceFactorWitness.ofKrausFamily_covarianceAdmissible
    {r : ℕ} (K : KrausFamily r) :
    (genericInducedMueller K).CovarianceAdmissible := by
  exact CovarianceFactorWitness.covarianceAdmissible
    (CovarianceFactorWitness.ofKrausFamily K)

theorem CovarianceFactorWitness.ofKrausFamily_reconstructs
    {r : ℕ} (K : KrausFamily r) :
    MuellerEnsemble.inducedMueller
        (CovarianceFactorWitness.ofKrausFamily K).toEnsemble =
      genericInducedMueller K := by
  exact inducedMueller_toEnsemble_eq
    (CovarianceFactorWitness.ofKrausFamily K)

end MuellerEnsemble
end LeanPolar
