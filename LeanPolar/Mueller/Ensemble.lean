module

public import LeanPolar.Jones.MuellerCovariance
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Matrix.Order

/-!
# Finite Jones ensembles and Mueller covariance

This module extends the deterministic Jones-to-Mueller bridge to a finite
non-coherent ensemble.  Each member acts on coherency states by
`C ↦ K i C (K i)ᴴ`; the ensemble Mueller operator is the sum of those
deterministic actions.  Its convention-fixed covariance is consequently a
finite sum of scaled Jones Gram matrices and is positive semidefinite.

The covariance layer is now bidirectional: every finite Jones ensemble is
covariance-admissible, and every matrix satisfying the declared
`CovarianceAdmissible` predicate has a four-term Jones-ensemble
representation.  This is a converse for the selected covariance coordinate
cone, not a theorem about passivity, reciprocity, gain bounds, or realization by
a particular laboratory device.  Those stronger claims live in the separate
operational and passivity layers.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder
open scoped MatrixOrder

namespace MuellerEnsemble

/-- A four-term finite Jones ensemble.  Four terms match the dimension of the
convention-fixed covariance representation while zero terms represent lower
rank and zero cases uniformly. -/
abbrev JonesEnsemble := Fin 4 → JonesMat

/-! The next definitions make the finite-dimensional factor interface
explicit.  A four-column complex factor is decoded column-by-column in the
same row-major order used by `JonesMat.rowMajorVectorized`. -/

/-- The `i`-th column of a four-by-four factor, represented as a `4 × 1`
matrix so it can be fed to the row-major Jones decoder. -/
noncomputable def columnVector (V : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    Matrix (Fin 4) (Fin 1) ℂ :=
  fun row _ => V row i

/-- Decode a row-major four-vector into a Jones matrix. -/
noncomputable def rowMajorUnvectorized
    (v : Matrix (Fin 4) (Fin 1) ℂ) : JonesMat :=
  !![v 0 0, v 1 0; v 2 0, v 3 0]

@[simp]
theorem rowMajorVectorized_unvectorized
    (v : Matrix (Fin 4) (Fin 1) ℂ) :
    JonesMat.rowMajorVectorized (rowMajorUnvectorized v) = v := by
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [JonesMat.rowMajorVectorized, rowMajorUnvectorized]

/-- Turn a four-column complex factor into a four-term Jones ensemble. -/
noncomputable def ensembleFromFactor
    (V : Matrix (Fin 4) (Fin 4) ℂ) : JonesEnsemble :=
  fun i => rowMajorUnvectorized (columnVector V i)

@[simp]
theorem rowMajorVectorized_ensembleFromFactor
    (V : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    JonesMat.rowMajorVectorized (ensembleFromFactor V i) = columnVector V i := by
  exact rowMajorVectorized_unvectorized (columnVector V i)

/-- The Mueller matrix induced by a finite non-coherent Jones ensemble. -/
noncomputable def inducedMueller (K : JonesEnsemble) : MuellerMatrix :=
  ∑ i, LeanPolar.inducedMueller (K i)

@[simp]
theorem inducedMueller_apply (K : JonesEnsemble) :
    inducedMueller K = ∑ i, LeanPolar.inducedMueller (K i) := rfl

/-- The corresponding ensemble action on coherency matrices. -/
noncomputable def actCoherency (K : JonesEnsemble) (C : Coherency) : Coherency :=
  ∑ i, JonesMat.actCoherency (K i) C

/-- Each deterministic Jones member preserves positive semidefiniteness. -/
theorem actCoherency_posSemidef (K : JonesEnsemble) (C : Coherency)
    (hC : C.PosSemidef) :
    ∀ i, (JonesMat.actCoherency (K i) C).PosSemidef := by
  intro i
  exact JonesMat.actCoherency_posSemidef (K i) C hC

/-- A finite Jones ensemble preserves positive semidefiniteness. -/
theorem actCoherency_posSemidef_sum (K : JonesEnsemble) (C : Coherency)
    (hC : C.PosSemidef) : (actCoherency K C).PosSemidef := by
  rw [actCoherency]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    JonesMat.actCoherency_posSemidef (K i) C hC)

set_option maxHeartbeats 3000000 in
/-- The covariance of an ensemble is the finite sum of deterministic Jones
Gram matrices.  The row-major vectorization and the `1/2` normalization are
kept explicit for auditability. -/
theorem covariance_eq_sum_scaled_gram (K : JonesEnsemble) :
    muellerToCoherency (inducedMueller K) =
      ∑ i,
        (1 / 2 : ℝ) •
          (JonesMat.rowMajorVectorized (K i) *
            (JonesMat.rowMajorVectorized (K i)).conjTranspose) := by
  change muellerToCoherencyLinear (∑ i, LeanPolar.inducedMueller (K i)) = _
  rw [map_sum]
  simp_rw [muellerToCoherencyLinear_apply,
    muellerToCoherency_inducedMueller_eq_scaled_gram]

set_option maxHeartbeats 3000000 in
/-- A factorization witness is sufficient to reconstruct a Mueller matrix from
a finite Jones ensemble.  This is the converse interface needed by the
certificate layer; the separate theorem that every PSD covariance admits such
a factor is intentionally left explicit rather than hidden in this result. -/
theorem exists_ensemble_of_covariance_factor
    (M : MuellerMatrix) (V : Matrix (Fin 4) (Fin 4) ℂ)
    (hfactor :
      muellerToCoherency M =
        (1 / 2 : ℝ) • (V * V.conjTranspose)) :
    ∃ K : JonesEnsemble, inducedMueller K = M := by
  let K : JonesEnsemble := ensembleFromFactor V
  refine ⟨K, ?_⟩
  apply muellerToCoherency_injective
  rw [covariance_eq_sum_scaled_gram, hfactor]
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    simp [K, ensembleFromFactor, columnVector, rowMajorUnvectorized,
      JonesMat.rowMajorVectorized, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.conjTranspose,
      Fin.sum_univ_succ] <;>
      ring

/-! The next lemma exposes the ambient C⋆-algebra factorization supplied by
Mathlib.  It is deliberately kept separate from the finite `Fin 4` Jones
ensemble constructor: the scalar normalization and the row-major decoding are
handled by the theorem above, while this lemma records only the PSD-to-factor
step. -/

/-- A positive-semidefinite complex matrix admits a conjugate-transpose factor.

This is the algebraic factorization needed before choosing a finite Jones
ensemble; it makes no claim about passivity, reciprocity, or a laboratory
device decomposition. -/
theorem exists_conjTranspose_mul_factor
    (H : Matrix (Fin 4) (Fin 4) ℂ) (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℂ, H = B.conjTranspose * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  refine ⟨B, ?_⟩
  simpa [Matrix.star_eq_conjTranspose] using hB

/-- A positive-semidefinite covariance matrix admits the normalization used by
the finite Jones Gram bridge.  The square-root scalar is kept explicit: the
ensemble covariance contributes one half of `V Vᴴ`, so `V` is chosen as
`√2 • Bᴴ` for the ambient factor `H = Bᴴ B`. -/
theorem exists_scaled_conjTranspose_factor
    (H : Matrix (Fin 4) (Fin 4) ℂ) (hH : H.PosSemidef) :
    ∃ V : Matrix (Fin 4) (Fin 4) ℂ,
      H = (1 / 2 : ℝ) • (V * V.conjTranspose) := by
  have hH2 : ((2 : ℝ) • H).PosSemidef := hH.smul (by norm_num)
  obtain ⟨B, hB⟩ :=
    exists_conjTranspose_mul_factor ((2 : ℝ) • H) hH2
  refine ⟨B.conjTranspose, ?_⟩
  calc
    H = (1 / 2 : ℝ) • ((2 : ℝ) • H) := by
      ext row column
      simp
    _ = (1 / 2 : ℝ) • (B.conjTranspose * B) := by rw [hB]
    _ = (1 / 2 : ℝ) • (B.conjTranspose * (B.conjTranspose).conjTranspose) := by
      simp [Matrix.conjTranspose_conjTranspose]

/-- Every matrix in the repository's covariance-admissibility cone has a
finite Jones-ensemble witness.  The statement is deliberately phrased using
`CovarianceAdmissible`: it is a converse for the selected covariance
coordinate cone, not a theorem about complete Mueller physicality or about a
particular laboratory device decomposition. -/
theorem exists_ensemble_of_covarianceAdmissible
    (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ K : JonesEnsemble, inducedMueller K = M := by
  obtain ⟨V, hV⟩ :=
    exists_scaled_conjTranspose_factor (muellerToCoherency M) hM
  exact exists_ensemble_of_covariance_factor M V hV

/-- Every finite Jones ensemble lies in the narrow covariance cone used by
the certificate layer. -/
theorem inducedMueller_covarianceAdmissible (K : JonesEnsemble) :
    (inducedMueller K).CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible]
  change
      (muellerToCoherencyLinear
      (∑ i, LeanPolar.inducedMueller (K i))).PosSemidef
  rw [map_sum]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => by
    simpa only [MuellerMatrix.CovarianceAdmissible,
      muellerToCoherencyLinear_apply] using
      (LeanPolar.inducedMueller_covarianceAdmissible (K i)))

/-- A two-component ensemble embedded in the four-term interface. -/
noncomputable def twoJonesEnsemble (J₀ J₁ : JonesMat) : JonesEnsemble :=
  ![J₀, J₁, 0, 0]

theorem twoJonesEnsemble_covarianceAdmissible (J₀ J₁ : JonesMat) :
    (inducedMueller (twoJonesEnsemble J₀ J₁)).CovarianceAdmissible := by
  exact inducedMueller_covarianceAdmissible (twoJonesEnsemble J₀ J₁)

end MuellerEnsemble

end LeanPolar
