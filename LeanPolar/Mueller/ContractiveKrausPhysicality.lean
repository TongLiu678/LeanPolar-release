module

public import LeanPolar.Mueller.KrausPassivity
import Mathlib.Analysis.Matrix.Order

/-!
# A contractive finite-Kraus Mueller layer

Covariance admissibility and complete positivity describe closure under
coherency maps, but neither excludes gain.  This file names the stronger
finite-dimensional layer in which an arbitrary finite Kraus image is equipped
with an aggregate contraction witness.  Theorems below expose the resulting
covariance, CP, trace, and `S₀` consequences while keeping laboratory
reciprocity and device realization outside the definition.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- A Mueller matrix has an arbitrary finite Jones/Kraus representation whose
aggregate adjoint Gram operator is contractive. -/
def ContractiveKrausRepresentable (M : MuellerMatrix) : Prop :=
  ∃ (r : ℕ) (K : KrausFamily r),
    genericInducedMueller K = M ∧ KrausContraction K

theorem ContractiveKrausRepresentable.krausMuellerRepresentable
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    KrausMuellerRepresentable M := by
  rcases hM with ⟨r, K, hK, _⟩
  exact ⟨r, K, hK⟩

theorem ContractiveKrausRepresentable.covarianceAdmissible
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    M.CovarianceAdmissible := by
  exact hM.krausMuellerRepresentable.covarianceAdmissible

theorem ContractiveKrausRepresentable.completelyPositive
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r),
      GeneralKrausCompletelyPositive K := by
  rcases hM with ⟨r, K, _, hcontract⟩
  exact ⟨r, K, generalKrausCompletelyPositive K⟩

theorem ContractiveKrausRepresentable.trace_nonincreasing
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C := by
  rcases hM with ⟨r, K, hrepresentation, hcontract⟩
  rw [← hrepresentation, genericInducedMueller_act_toCoherency]
  rw [Coherency.toCoherency_toStokes C hC.isHermitian]
  exact krausAct_trace_posSemidef_le K C hC hcontract

theorem ContractiveKrausRepresentable.act_s0_le
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 := by
  rcases hM with ⟨r, K, hrepresentation, hcontract⟩
  rw [← hrepresentation]
  exact genericInducedMueller_act_s0_le K s hs hcontract

end MuellerEnsemble
end LeanPolar
