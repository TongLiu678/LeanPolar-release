module

public import LeanPolar.Mueller.OperationalPhysicalityExtensions
import Mathlib.Analysis.Matrix.Order

/-!
# Choi-style covariance witnesses for finite Jones ensembles

The repository's `muellerToCoherency` map is the row-major, convention-fixed
covariance map.  For a finite Jones ensemble it is also a scaled sum of
rank-one Kraus/Choi terms.  This file names that object explicitly and proves
the bridge without silently identifying covariance positivity with every
laboratory notion of Mueller physicality.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- The Choi-style covariance witness of a weighted finite Jones ensemble.
The factor `1/2` is the normalization inherited from LeanPolar's fixed
Mueller-to-coherency convention. -/
noncomputable def weightedEnsembleChoi
    (w : EnsembleWeights) (K : JonesEnsemble) : ComplexMatrix4 :=
  ∑ i, (w i) •
    ((1 / 2 : ℝ) •
      (JonesMat.rowMajorVectorized (K i) *
        (JonesMat.rowMajorVectorized (K i)).conjTranspose))

/-- The covariance matrix of a weighted Jones ensemble is exactly its named
Choi-style witness. -/
theorem muellerToCoherency_weightedInducedMueller_eq_weightedEnsembleChoi
    (w : EnsembleWeights) (K : JonesEnsemble) :
    muellerToCoherency (weightedInducedMueller w K) =
      weightedEnsembleChoi w K := by
  unfold weightedInducedMueller weightedEnsembleChoi
  change muellerToCoherencyLinear
      (∑ i, (w i) • LeanPolar.inducedMueller (K i)) = _
  rw [map_sum]
  simp_rw [map_smul, muellerToCoherencyLinear_apply,
    muellerToCoherency_inducedMueller_eq_scaled_gram]

/-- A named Choi-style covariance equality reconstructs the weighted Mueller
ensemble itself.  This is the reverse direction of the covariance map, using
injectivity of the fixed Mueller-to-coherency coordinates rather than only
the PSD consequence. -/
theorem weightedChoi_reconstructs_weightedInducedMueller
    {M : MuellerMatrix} (w : EnsembleWeights) (K : JonesEnsemble)
    (hM : muellerToCoherency M = weightedEnsembleChoi w K) :
    M = weightedInducedMueller w K := by
  apply muellerToCoherency_injective
  calc
    muellerToCoherency M = weightedEnsembleChoi w K := hM
    _ = muellerToCoherency (weightedInducedMueller w K) :=
      (muellerToCoherency_weightedInducedMueller_eq_weightedEnsembleChoi
        w K).symm

/-- Nonnegative ensemble weights make the Choi-style witness positive
semidefinite. -/
theorem weightedEnsembleChoi_posSemidef
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedEnsembleChoi w K).PosSemidef := by
  unfold weightedEnsembleChoi
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => by
    have hgram :
        (JonesMat.rowMajorVectorized (K i) *
          (JonesMat.rowMajorVectorized (K i)).conjTranspose).PosSemidef :=
      Matrix.posSemidef_self_mul_conjTranspose
        (JonesMat.rowMajorVectorized (K i))
    exact hgram.smul (by positivity) |>.smul (hw i))

/-- A weighted finite ensemble is covariance-admissible because its
convention-fixed covariance is the positive Choi-style witness above. -/
theorem weightedInducedMueller_covarianceAdmissible_via_choi
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedInducedMueller w K).CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible,
    muellerToCoherency_weightedInducedMueller_eq_weightedEnsembleChoi]
  exact weightedEnsembleChoi_posSemidef w K hw

/-- A finite operational witness exposes the exact Choi-style covariance
factorization together with its PSD conclusion. -/
theorem FiniteOperationalWitness.choi_representation
    {M : MuellerMatrix} (witness : FiniteOperationalWitness M) :
    ∃ w K,
      muellerToCoherency M = weightedEnsembleChoi w K ∧
        (weightedEnsembleChoi w K).PosSemidef := by
  refine ⟨witness.weights, witness.ensemble, ?_, ?_⟩
  · calc
      muellerToCoherency M =
          muellerToCoherency
            (weightedInducedMueller witness.weights witness.ensemble) :=
        congrArg muellerToCoherency witness.representation
      _ = weightedEnsembleChoi witness.weights witness.ensemble :=
        muellerToCoherency_weightedInducedMueller_eq_weightedEnsembleChoi
          witness.weights witness.ensemble
  · exact weightedEnsembleChoi_posSemidef witness.weights witness.ensemble
      witness.weights_nonneg

end MuellerEnsemble
end LeanPolar
