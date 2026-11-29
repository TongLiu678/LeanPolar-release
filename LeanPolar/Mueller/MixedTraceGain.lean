module

public import LeanPolar.Mueller.TraceGain
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Mixed-state trace bounds for finite passive Jones ensembles

`TraceGain.lean` first states the intensity bound for a pure Jones input.  A
general two-dimensional PSD coherency matrix is a sum of two pure coherencies;
this module makes that finite decomposition explicit and lifts the same bound
to every PSD input.  The result is still scoped to the declared finite passive
Jones ensemble, but it is no longer restricted to rank-one inputs.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped MatrixOrder
open scoped ComplexOrder

/-- The conjugate-transpose factor `Bᴴ B` is the sum of the two pure
coherencies formed from the conjugated rows of `B`. -/
def rowFactor (B : Matrix (Fin 2) (Fin 2) ℂ) (r : Fin 2) : JonesVec :=
  fun j => star (B r j)

theorem conjTranspose_mul_eq_sum_rowFactor_coherency
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    B.conjTranspose * B =
      ∑ r : Fin 2, (rowFactor B r).toCoherency := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp [rowFactor, JonesVec.toCoherency, Matrix.vecMulVec_apply,
      Matrix.mul_apply, Matrix.conjTranspose, Fin.sum_univ_two,
      Complex.star_def]

private theorem coherencyIntensity_sum (C D : Coherency) :
    MuellerEnsemble.coherencyIntensity (C + D) =
      MuellerEnsemble.coherencyIntensity C +
        MuellerEnsemble.coherencyIntensity D := by
  simp [MuellerEnsemble.coherencyIntensity, Matrix.trace_add]

private theorem weightedActCoherency_sum
    (w : EnsembleWeights) (K : JonesEnsemble) (C D : Coherency) :
    weightedActCoherency w K (C + D) =
      weightedActCoherency w K C + weightedActCoherency w K D := by
  unfold weightedActCoherency
  simp [JonesMat.actCoherency, Matrix.mul_add, Matrix.add_mul,
    smul_add, Finset.sum_add_distrib]

/-- A sub-normalized weighted ensemble of passive Jones operators cannot
increase the trace of any two-dimensional PSD coherency input. -/
theorem weightedActCoherency_trace_posSemidef_le
    (w : EnsembleWeights) (K : JonesEnsemble) (C : Coherency)
    (hC : C.PosSemidef)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : IsPassiveEnsemble K) :
    coherencyIntensity (weightedActCoherency w K C) ≤
      coherencyIntensity C := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  have hCfactor : C = B.conjTranspose * B := by
    simpa [Matrix.star_eq_conjTranspose] using hB
  rw [hCfactor, conjTranspose_mul_eq_sum_rowFactor_coherency]
  simp only [Fin.sum_univ_two]
  rw [weightedActCoherency_sum, coherencyIntensity_sum]
  have h0 := weightedActCoherency_trace_pure_le w K (rowFactor B 0)
    hw_nonneg hw_total hK
  have h1 := weightedActCoherency_trace_pure_le w K (rowFactor B 1)
    hw_nonneg hw_total hK
  have hsum := add_le_add h0 h1
  simpa [coherencyIntensity, Matrix.trace_add, hB,
    conjTranspose_mul_eq_sum_rowFactor_coherency] using hsum

end MuellerEnsemble
end LeanPolar
