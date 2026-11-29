module

public import LeanPolar.Mueller.TraceGain
import Mathlib.Analysis.Matrix.Order

/-!
# Trace monotonicity for arbitrary positive coherency inputs

The pure-state trace theorem in Mueller.TraceGain is useful for phasor
examples, but a non-coherent coherency matrix is the natural input to a
Mueller action.  This module lifts passivity to that full positive cone.
The statement is algebraic: it concerns the real trace of a complex
coherency matrix, not a calibrated Poynting-flux measurement.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder MatrixOrder
open Matrix

/-! ## A trace pairing of positive semidefinite matrices is nonnegative -/

theorem trace_mul_posSemidef_nonneg
    {A B : Coherency} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A * B)).re := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hX, star_eq_conjTranspose]
  have hP : (X * B * Xᴴ).PosSemidef := hB.mul_mul_conjTranspose_same X
  have htrace : 0 ≤ (X * B * Xᴴ).trace := hP.trace_nonneg
  have hreal : 0 ≤ ((X * B * Xᴴ).trace).re :=
    (RCLike.nonneg_iff.mp htrace).1
  rw [← Matrix.trace_mul_cycle X B Xᴴ]
  exact hreal

/-! ## Deterministic arbitrary-coherency trace monotonicity -/

theorem passive_coherencyIntensity_actCoherency_le
    {J : JonesMat} (hJ : JonesMat.IsPassive J)
    (C : Coherency) (hC : C.PosSemidef) :
    MuellerEnsemble.coherencyIntensity (JonesMat.actCoherency J C) ≤
      MuellerEnsemble.coherencyIntensity C := by
  unfold MuellerEnsemble.coherencyIntensity JonesMat.actCoherency
  have hdef : (1 - J.conjTranspose * J).PosSemidef := hJ
  have hnonneg : 0 ≤ (Matrix.trace ((1 - J.conjTranspose * J) * C)).re :=
    trace_mul_posSemidef_nonneg hdef hC
  have hcycle : Matrix.trace (J * C * J.conjTranspose) =
      Matrix.trace (J.conjTranspose * J * C) := by
    exact Matrix.trace_mul_cycle J C J.conjTranspose
  rw [hcycle]
  have htrace : Matrix.trace ((1 - J.conjTranspose * J) * C) =
      Matrix.trace C - Matrix.trace (J.conjTranspose * J * C) := by
    simp only [Matrix.sub_mul, Matrix.one_mul]
    rw [Matrix.trace_sub]
  rw [htrace] at hnonneg
  exact_mod_cast sub_nonneg.mp hnonneg

/-! The intensity of a positive coherency input is nonnegative. -/

theorem coherencyIntensity_nonneg_of_posSemidef
    {C : Coherency} (hC : C.PosSemidef) :
    0 ≤ MuellerEnsemble.coherencyIntensity C := by
  unfold MuellerEnsemble.coherencyIntensity
  exact (RCLike.nonneg_iff.mp hC.trace_nonneg).1

/-! ## Finite sub-normalized passive ensembles -/

theorem weightedActCoherency_trace_posSemidef_le
    (w : MuellerEnsemble.EnsembleWeights)
    (K : MuellerEnsemble.JonesEnsemble)
    (C : Coherency) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1)
    (hK : MuellerEnsemble.IsPassiveEnsemble K)
    (hC : C.PosSemidef) :
    MuellerEnsemble.coherencyIntensity
        (MuellerEnsemble.weightedActCoherency w K C) ≤
      MuellerEnsemble.coherencyIntensity C := by
  unfold MuellerEnsemble.coherencyIntensity MuellerEnsemble.weightedActCoherency
  simp only [Matrix.trace_sum, Matrix.trace_smul]
  simp
  have hterm : ∀ i : Fin 4,
      w i * (Matrix.trace (JonesMat.actCoherency (K i) C)).re ≤
        w i * (Matrix.trace C).re := by
    intro i
    exact mul_le_mul_of_nonneg_left
      (show MuellerEnsemble.coherencyIntensity
          (JonesMat.actCoherency (K i) C) ≤
        MuellerEnsemble.coherencyIntensity C from
        passive_coherencyIntensity_actCoherency_le (hK i) C hC)
      (hw_nonneg i)
  have hsum :
      (∑ i, w i * (Matrix.trace (JonesMat.actCoherency (K i) C)).re) ≤
        ∑ i, w i * (Matrix.trace C).re := by
    exact Finset.sum_le_sum (fun i _ => hterm i)
  calc
    (∑ i, w i * (Matrix.trace (JonesMat.actCoherency (K i) C)).re) ≤
        ∑ i, w i * (Matrix.trace C).re := hsum
    _ = (∑ i, w i) * (Matrix.trace C).re := by
      rw [Finset.sum_mul]
    _ ≤ 1 * (Matrix.trace C).re := by
      exact mul_le_mul_of_nonneg_right hw_total
        (coherencyIntensity_nonneg_of_posSemidef hC)
    _ = (Matrix.trace C).re := by simp

end LeanPolar
