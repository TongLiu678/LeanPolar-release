module

public import LeanPolar.Mueller.Passivity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Weighted Jones contraction and trace bounds

The weighted finite-Jones layer has a matrix-level contraction condition in
addition to the memberwise passive condition.  This file exposes the
condition and begins the exact quadratic-form bridge used by the mixed-state
trace theory.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- The weighted adjoint Gram operator of a finite Jones ensemble. -/
noncomputable def weightedAdjointGram (w : EnsembleWeights)
    (K : JonesEnsemble) : JonesMat :=
  ∑ i, (w i) • ((K i).conjTranspose * K i)

/-- A weighted Jones ensemble is contractive when its aggregate adjoint Gram
operator is below the identity. -/
def WeightedContraction (w : EnsembleWeights) (K : JonesEnsemble) : Prop :=
  Matrix.PosSemidef (1 - weightedAdjointGram w K)

theorem weightedEnsembleIntensity_toComplex_eq_quadratic
    (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec) :
    (weightedEnsembleIntensity w K ψ : ℂ) =
      dotProduct (star ψ) (Matrix.mulVec (weightedAdjointGram w K) ψ) := by
  unfold weightedEnsembleIntensity weightedAdjointGram
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec,
    dotProduct_sum, dotProduct_smul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.real_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [JonesMat.intensity_mulVec_eq_quadraticForm]

theorem weightedContraction_intensity_le
    (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec)
    (hC : WeightedContraction w K) :
    weightedEnsembleIntensity w K ψ ≤ JonesVec.intensity ψ := by
  have hq := hC.dotProduct_mulVec_nonneg ψ
  have hdefect :
      dotProduct (star ψ)
          (Matrix.mulVec (1 - weightedAdjointGram w K) ψ) =
        ((JonesVec.intensity ψ -
          weightedEnsembleIntensity w K ψ : ℝ) : ℂ) := by
    calc
      dotProduct (star ψ)
          (Matrix.mulVec (1 - weightedAdjointGram w K) ψ) =
          dotProduct (star ψ)
            (ψ - Matrix.mulVec (weightedAdjointGram w K) ψ) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = dotProduct (star ψ) ψ -
          dotProduct (star ψ) (Matrix.mulVec (weightedAdjointGram w K) ψ) := by
            simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
            ring
      _ = ((JonesVec.intensity ψ -
          weightedEnsembleIntensity w K ψ : ℝ) : ℂ) := by
            rw [JonesMat.star_dotProduct_self_eq_intensity,
              Complex.ofReal_sub,
              weightedEnsembleIntensity_toComplex_eq_quadratic]
  rw [hdefect] at hq
  exact sub_nonneg.mp (Complex.zero_le_real.mp hq)

end MuellerEnsemble
end LeanPolar
