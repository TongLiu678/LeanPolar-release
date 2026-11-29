module

public import LeanPolar.Mueller.CompletePositivity
public import LeanPolar.Jones.Energy
import Mathlib.Analysis.Matrix.Order

/-!
# Weighted finite Jones ensembles: a separate passivity layer

`Mueller.Ensemble` and `Mueller.CompletePositivity` establish two algebraic
properties of finite Jones families: covariance-PSD admissibility and complete
positivity.  Neither property is a power or gain statement.  This module adds
the next layer explicitly.

The weights are real and nonnegative.  A total weight at most one models a
sub-normalized non-coherent mixture; the missing mass may be interpreted as
loss into an unmodelled outcome.  Under these hypotheses, every passive Jones
member gives a weighted intensity that cannot exceed the incident intensity.

The theorem is intentionally stated for Jones phasor intensity, matching the
existing `JonesMat.IsPassive` API.  It is not a Poynting-flux theorem and does
not infer reciprocity, dispersion, or realization by a particular instrument.
The covariance and CP theorems remain separate so that the word
"physicality" is not overloaded.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder
open scoped MatrixOrder

namespace MuellerEnsemble

/-! ## Weighted actions and structural predicates -/

/-- A nonnegative weight field for the four-term ensemble interface. -/
abbrev EnsembleWeights := Fin 4 → ℝ

/-- The non-coherent weighted action on a coherency matrix. -/
noncomputable def weightedActCoherency (w : EnsembleWeights)
    (K : JonesEnsemble) (C : Coherency) : Coherency :=
  ∑ i, (w i) • JonesMat.actCoherency (K i) C

/-- The corresponding weighted Mueller operator. -/
noncomputable def weightedInducedMueller (w : EnsembleWeights)
    (K : JonesEnsemble) : MuellerMatrix :=
  ∑ i, (w i) • LeanPolar.inducedMueller (K i)

/-- Every member of a finite family is passive at the Jones level. -/
def IsPassiveEnsemble (K : JonesEnsemble) : Prop :=
  ∀ i, JonesMat.IsPassive (K i)

/-- Weighted coherency propagation preserves positive semidefiniteness when
every weight is nonnegative. -/
theorem weightedActCoherency_posSemidef
    (w : EnsembleWeights) (K : JonesEnsemble) (C : Coherency)
    (hw : ∀ i, 0 ≤ w i) (hC : C.PosSemidef) :
    (weightedActCoherency w K C).PosSemidef := by
  unfold weightedActCoherency
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    (JonesMat.actCoherency_posSemidef (K i) C hC).smul (hw i))

/-- A nonnegative weighted sum of Jones-induced Mueller matrices remains in
the repository's covariance-PSD cone.  This is deliberately weaker than a
complete laboratory Mueller-physicality theorem. -/
theorem weightedInducedMueller_covarianceAdmissible
    (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedInducedMueller w K).CovarianceAdmissible := by
  rw [MuellerMatrix.CovarianceAdmissible]
  change
    (muellerToCoherencyLinear
      (∑ i, (w i) • LeanPolar.inducedMueller (K i))).PosSemidef
  rw [map_sum]
  simp_rw [map_smul]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => by
    have hi := LeanPolar.inducedMueller_covarianceAdmissible (K i)
    rw [MuellerMatrix.CovarianceAdmissible] at hi
    simpa only [muellerToCoherencyLinear_apply] using hi.smul (hw i))

/-! ## A weighted intensity specification -/

/-- The intensity carried by a weighted non-coherent Jones family for one
incident Jones phasor. -/
noncomputable def weightedEnsembleIntensity (w : EnsembleWeights)
    (K : JonesEnsemble) (psi : JonesVec) : ℝ :=
  ∑ i, w i * JonesVec.intensity (Matrix.mulVec (K i) psi)

/-- Sub-normalized nonnegative mixtures of passive Jones members cannot
increase the incident Jones intensity. -/
theorem weightedEnsembleIntensity_le
    (w : EnsembleWeights) (K : JonesEnsemble) (psi : JonesVec)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : IsPassiveEnsemble K) :
    weightedEnsembleIntensity w K psi ≤ JonesVec.intensity psi := by
  unfold weightedEnsembleIntensity
  have hterm : ∀ i : Fin 4,
      w i * JonesVec.intensity (Matrix.mulVec (K i) psi) ≤
        w i * JonesVec.intensity psi := by
    intro i
    exact mul_le_mul_of_nonneg_left ((hK i).intensity_le psi) (hw_nonneg i)
  have hsum :
      (∑ i, w i * JonesVec.intensity (Matrix.mulVec (K i) psi)) ≤
        ∑ i, w i * JonesVec.intensity psi := by
    exact Finset.sum_le_sum (fun i _ => hterm i)
  calc
    (∑ i, w i * JonesVec.intensity (Matrix.mulVec (K i) psi)) ≤
        ∑ i, w i * JonesVec.intensity psi := hsum
    _ = (∑ i, w i) * JonesVec.intensity psi := by
      rw [Finset.sum_mul]
    _ ≤ 1 * JonesVec.intensity psi := by
      exact mul_le_mul_of_nonneg_right hw_total (JonesVec.intensity_nonneg psi)
    _ = JonesVec.intensity psi := by simp

/-! ## Boundary canary -/

/-- The all-zero weight family has zero weighted intensity. -/
theorem zeroWeights_weightedEnsembleIntensity
    (K : JonesEnsemble) (psi : JonesVec) :
    weightedEnsembleIntensity (fun _ => 0) K psi = 0 := by
  simp [weightedEnsembleIntensity]

end MuellerEnsemble

end LeanPolar
