module

public import LeanPolar.Mueller.Passivity
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coherency trace and Jones passivity

`JonesMat.IsPassive` is defined at the operator level and its first
consequence is an inequality for the squared norm of a Jones phasor.  This
file records the corresponding coherency statement explicitly.  The trace
of a pure coherency matrix is the phasor intensity, so the Jones-level bound
can be transported without introducing a second convention for `S₀`.

The result is intentionally about the algebraic coherency trace.  It is not a
Poynting-flux theorem: impedance factors, propagation normalization and
laboratory power calibration remain outside this layer.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace MuellerEnsemble

/-! ## Trace as the coherency intensity -/

/-- The real intensity represented by a Hermitian coherency matrix. -/
noncomputable def coherencyIntensity (C : Coherency) : ℝ :=
  (Matrix.trace C).re

@[simp]
theorem coherencyIntensity_toCoherency (ψ : JonesVec) :
    coherencyIntensity ψ.toCoherency = JonesVec.intensity ψ := by
  simp [coherencyIntensity]

/-! ## Deterministic Jones actions -/

/-- Jones propagation of a pure coherency has the output phasor intensity as
its trace. -/
@[simp]
theorem coherencyIntensity_actCoherency_pure (J : JonesMat) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) =
      JonesVec.intensity (Matrix.mulVec J ψ) := by
  rw [← JonesVec.toCoherency_mulVec J ψ]
  simp [coherencyIntensity]

/-- A passive Jones operator cannot increase the trace of any pure-state
coherency matrix. -/
theorem passive_coherencyIntensity_actCoherency_pure_le
    {J : JonesMat} (hJ : JonesMat.IsPassive J) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  simpa only [coherencyIntensity_actCoherency_pure,
    coherencyIntensity_toCoherency] using hJ.intensity_le ψ

/-! ## Finite weighted ensembles -/

/-- The trace of a weighted pure-state ensemble action is exactly the
weighted sum of the individual Jones intensities. -/
theorem weightedActCoherency_trace_pure_eq
    (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec) :
    coherencyIntensity
        (weightedActCoherency w K ψ.toCoherency) =
      weightedEnsembleIntensity w K ψ := by
  unfold coherencyIntensity weightedActCoherency weightedEnsembleIntensity
  simp_rw [Matrix.trace_sum, Matrix.trace_smul,
    ← JonesVec.toCoherency_mulVec (K _) ψ]
  simp [Complex.smul_re, JonesVec.toCoherency_trace, JonesVec.intensity]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-! The previous equality plus the existing weighted Jones inequality gives
the trace/gain statement used by the certificate-facing layer. -/

/-- A sub-normalized weighted ensemble of passive Jones operators cannot
increase the trace of a pure coherency input. -/
theorem weightedActCoherency_trace_pure_le
    (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : IsPassiveEnsemble K) :
    coherencyIntensity
        (weightedActCoherency w K ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  rw [weightedActCoherency_trace_pure_eq]
  simpa only [coherencyIntensity_toCoherency] using
    weightedEnsembleIntensity_le w K ψ hw_nonneg hw_total hK

end MuellerEnsemble

end LeanPolar
