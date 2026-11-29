module

public import LeanPolar.Mueller.MixedTraceGain
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deterministic Jones trace laws for mixed coherency states

The pure-state energy lemmas already connect Jones passivity and intensity.
This file lifts the same statements to every positive-semidefinite coherency
matrix by the explicit two-row factorization used by `MixedTraceGain`.
The result is still an algebraic coherency-trace statement, not a Poynting or
laboratory power theorem.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder
open scoped MatrixOrder

namespace MuellerEnsemble

private theorem coherencyIntensity_add (C D : Coherency) :
    coherencyIntensity (C + D) =
      coherencyIntensity C + coherencyIntensity D := by
  simp [coherencyIntensity, Matrix.trace_add]

private theorem actCoherency_add (J : JonesMat) (C D : Coherency) :
    JonesMat.actCoherency J (C + D) =
      JonesMat.actCoherency J C + JonesMat.actCoherency J D := by
  unfold JonesMat.actCoherency
  simp [Matrix.mul_add, Matrix.add_mul]

private theorem lossless_pure_trace_eq
    {J : JonesMat} (hJ : JonesMat.IsLossless J) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) =
      coherencyIntensity ψ.toCoherency := by
  simpa only [coherencyIntensity_actCoherency_pure,
    coherencyIntensity_toCoherency] using hJ.intensity_eq ψ

private theorem passive_pure_trace_le
    {J : JonesMat} (hJ : JonesMat.IsPassive J) (ψ : JonesVec) :
    coherencyIntensity (JonesMat.actCoherency J ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  exact passive_coherencyIntensity_actCoherency_pure_le hJ ψ

theorem lossless_actCoherency_trace_eq
    {J : JonesMat} (hJ : JonesMat.IsLossless J)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity (JonesMat.actCoherency J C) =
      coherencyIntensity C := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  have hCfactor : C = B.conjTranspose * B := by
    simpa [Matrix.star_eq_conjTranspose] using hB
  rw [hCfactor, conjTranspose_mul_eq_sum_rowFactor_coherency]
  simp only [Fin.sum_univ_two]
  rw [actCoherency_add]
  simp only [coherencyIntensity_add]
  rw [lossless_pure_trace_eq hJ, lossless_pure_trace_eq hJ]

theorem passive_actCoherency_trace_le
    {J : JonesMat} (hJ : JonesMat.IsPassive J)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity (JonesMat.actCoherency J C) ≤
      coherencyIntensity C := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  have hCfactor : C = B.conjTranspose * B := by
    simpa [Matrix.star_eq_conjTranspose] using hB
  rw [hCfactor, conjTranspose_mul_eq_sum_rowFactor_coherency]
  simp only [Fin.sum_univ_two]
  rw [actCoherency_add]
  simp only [coherencyIntensity_add]
  have h0 := passive_pure_trace_le hJ (rowFactor B 0)
  have h1 := passive_pure_trace_le hJ (rowFactor B 1)
  exact add_le_add h0 h1

end MuellerEnsemble

end LeanPolar
