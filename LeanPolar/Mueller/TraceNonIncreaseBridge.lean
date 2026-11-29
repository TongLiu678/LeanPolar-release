module

public import LeanPolar.Mueller.CovarianceJonesWitness
public import LeanPolar.Mueller.ContractiveKrausPhysicality
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-
# A converse trace-nonincreasing bridge for finite Jones ensembles

The covariance--Jones converse gives a finite Jones representation for every
matrix in the repository's covariance-PSD cone. This file adds the next
operational layer without conflating it with laboratory Mueller physicality:
the inputMarginal of the convention-fixed covariance is the aggregate
operator sum_i K_i^H K_i. Consequently covariance positivity together with
the PSD defect 1 - inputMarginal is equivalent to a finite contractive Kraus
representation.

The result is representation-independent for the declared finite CP model:
the predicate is stated directly on M, while the converse decodes a PSD
factor and transports the marginal certificate to its Jones family. It does
not claim dispersion, reciprocity, a particular laboratory instrument, or a
complete physicality criterion for every experimental Mueller matrix.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-! ## The input marginal of the covariance/Choi matrix -/

/-- Row-major tensor index for an output/input pair. The first component is
the Jones output row and the second is its input column. -/
def rowMajorIndex (o a : Fin 2) : Fin 4 := finProdFinEquiv (o, a)

/-- The two-dimensional input marginal of a covariance/Choi matrix.

The reversed matrix indices are intentional: a Gram entry is
K o b * conj (K o a), which is the (a,b) entry of K^H K after scalar
commutation. The factor 2 removes LeanPolar's covariance normalization. -/
noncomputable def inputMarginal (H : ComplexMatrix4) : JonesMat :=
  fun a b =>
    (2 : Complex) * (Finset.univ.sum fun o : Fin 2 =>
      H (rowMajorIndex o b) (rowMajorIndex o a))

/-- The covariance marginal of a finite Jones family is its aggregate adjoint
Gram operator. This is the algebraic trace-preserving/trace-decreasing
interface needed by the converse theorem below. -/
theorem inputMarginal_genericInducedMueller_eq_krausAdjointGram
    {r : Nat} (K : KrausFamily r) :
    inputMarginal (muellerToCoherency (genericInducedMueller K)) =
      krausAdjointGram K := by
  rw [muellerToCoherency_genericInducedMueller_eq]
  unfold inputMarginal krausAdjointGram
  ext a b
  fin_cases a <;> fin_cases b
  all_goals
    simp [rowMajorIndex, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose,
      JonesMat.rowMajorVectorized, Fin.sum_univ_two,
      finProdFinEquiv]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- A matrix is trace-nonincreasing in the declared covariance model when its
covariance is PSD and its input marginal has a PSD defect below the identity.
This is a matrix-level predicate; it does not mention a chosen Kraus factor. -/
def TraceNonIncreasingCovariance (M : MuellerMatrix) : Prop :=
  And M.CovarianceAdmissible
    (Matrix.PosSemidef (1 - inputMarginal (muellerToCoherency M)))

/-- A contractive finite Kraus representation implies the matrix-level
trace-nonincreasing covariance predicate. -/
theorem ContractiveKrausRepresentable.traceNonIncreasingCovariance
    {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    TraceNonIncreasingCovariance M := by
  rcases hM with ⟨r, K, hrepresentation, hcontract⟩
  constructor
  · rw [← hrepresentation]
    exact genericInducedMueller_covarianceAdmissible K
  · rw [← hrepresentation,
      inputMarginal_genericInducedMueller_eq_krausAdjointGram]
    exact hcontract

/-- Converse direction: the matrix-level covariance and marginal PSD
conditions decode to a four-term Jones family whose aggregate Gram operator
is contractive. -/
theorem traceNonIncreasingCovariance_contractiveKrausRepresentable
    {M : MuellerMatrix} (hM : TraceNonIncreasingCovariance M) :
    ContractiveKrausRepresentable M := by
  let witness := CovarianceFactorWitness.ofAdmissible M hM.1
  refine ⟨4, witness.toEnsemble, ?_, ?_⟩
  · exact inducedMueller_toEnsemble_eq witness
  · change Matrix.PosSemidef (1 - krausAdjointGram witness.toEnsemble)
    have hgen : genericInducedMueller witness.toEnsemble = M := by
      change inducedMueller witness.toEnsemble = M
      exact inducedMueller_toEnsemble_eq witness
    rw [← inputMarginal_genericInducedMueller_eq_krausAdjointGram
      (K := witness.toEnsemble), hgen]
    exact hM.2

/-- Exact characterization of the finite trace-nonincreasing covariance
layer. This is complete for the repository's declared finite CP model, not
for all laboratory meanings of Mueller physicality. -/
theorem traceNonIncreasingCovariance_iff_contractiveKrausRepresentable
    (M : MuellerMatrix) :
    TraceNonIncreasingCovariance M <->
      ContractiveKrausRepresentable M := by
  constructor
  · exact traceNonIncreasingCovariance_contractiveKrausRepresentable
  · exact ContractiveKrausRepresentable.traceNonIncreasingCovariance

end MuellerEnsemble
end LeanPolar
