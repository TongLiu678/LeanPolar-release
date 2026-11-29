module

public import LeanPolar.Mueller.KrausChannel
public import LeanPolar.Mueller.MixedTraceGain
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Trace/passivity for arbitrary finite Kraus families

`KrausChannel.lean` proves positivity and complete positivity for an arbitrary
finite Jones family.  This file adds a separate contraction hypothesis,
`KrausContraction`, and derives trace/intensity non-increase from it.  Keeping
the hypothesis explicit is important: covariance-PSD admissibility and
complete positivity do not by themselves prohibit gain.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder
open scoped MatrixOrder

/-- The adjoint Gram operator of an arbitrary finite Jones family. -/
noncomputable def krausAdjointGram {r : ℕ} (K : KrausFamily r) : JonesMat :=
  ∑ i, (K i).conjTranspose * K i

/-- A finite Kraus family is contractive when its aggregate adjoint Gram
operator lies below the identity. -/
def KrausContraction {r : ℕ} (K : KrausFamily r) : Prop :=
  Matrix.PosSemidef (1 - krausAdjointGram K)

/-- The total output intensity of an arbitrary finite Jones family on a pure
Jones input. -/
noncomputable def krausIntensity {r : ℕ} (K : KrausFamily r)
    (ψ : JonesVec) : ℝ :=
  ∑ i, JonesVec.intensity (Matrix.mulVec (K i) ψ)

theorem krausAct_trace_pure_eq {r : ℕ} (K : KrausFamily r)
    (ψ : JonesVec) :
    coherencyIntensity (krausAct K ψ.toCoherency) = krausIntensity K ψ := by
  calc
    coherencyIntensity (krausAct K ψ.toCoherency) =
        ∑ i, coherencyIntensity (JonesMat.actCoherency (K i) ψ.toCoherency) := by
          unfold krausAct
          simp [coherencyIntensity, Matrix.trace_sum]
    _ = ∑ i, JonesVec.intensity (Matrix.mulVec (K i) ψ) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact coherencyIntensity_actCoherency_pure (K i) ψ
    _ = krausIntensity K ψ := by
          rfl

theorem krausIntensity_toComplex_eq_quadratic
    {r : ℕ} (K : KrausFamily r) (ψ : JonesVec) :
    (krausIntensity K ψ : ℂ) =
      dotProduct (star ψ) (Matrix.mulVec (krausAdjointGram K) ψ) := by
  unfold krausIntensity krausAdjointGram
  simp only [Matrix.sum_mulVec, dotProduct_sum]
  simp only [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [JonesMat.intensity_mulVec_eq_quadraticForm]

theorem krausContraction_intensity_le
    {r : ℕ} (K : KrausFamily r) (ψ : JonesVec)
    (hK : KrausContraction K) :
    krausIntensity K ψ ≤ JonesVec.intensity ψ := by
  have hq := hK.dotProduct_mulVec_nonneg ψ
  have hdefect :
      dotProduct (star ψ)
          (Matrix.mulVec (1 - krausAdjointGram K) ψ) =
        ((JonesVec.intensity ψ - krausIntensity K ψ : ℝ) : ℂ) := by
    calc
      dotProduct (star ψ)
          (Matrix.mulVec (1 - krausAdjointGram K) ψ) =
          dotProduct (star ψ)
            (ψ - Matrix.mulVec (krausAdjointGram K) ψ) := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      _ = dotProduct (star ψ) ψ -
          dotProduct (star ψ) (Matrix.mulVec (krausAdjointGram K) ψ) := by
            simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply]
            ring
      _ = ((JonesVec.intensity ψ - krausIntensity K ψ : ℝ) : ℂ) := by
            rw [JonesMat.star_dotProduct_self_eq_intensity,
              Complex.ofReal_sub,
              krausIntensity_toComplex_eq_quadratic]
  rw [hdefect] at hq
  exact sub_nonneg.mp (Complex.zero_le_real.mp hq)

private theorem krausAct_sum {r : ℕ} (K : KrausFamily r) (C D : Coherency) :
    krausAct K (C + D) = krausAct K C + krausAct K D := by
  unfold krausAct
  simp [JonesMat.actCoherency, Matrix.mul_add, Matrix.add_mul,
    Finset.sum_add_distrib]

/-- The aggregate contraction bound lifts from pure Jones states to every
positive-semidefinite two-dimensional coherency input. -/
theorem krausAct_trace_posSemidef_le
    {r : ℕ} (K : KrausFamily r) (C : Coherency)
    (hC : C.PosSemidef) (hK : KrausContraction K) :
    coherencyIntensity (krausAct K C) ≤ coherencyIntensity C := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  have hCfactor : C = B.conjTranspose * B := by
    simpa [Matrix.star_eq_conjTranspose] using hB
  rw [hCfactor, conjTranspose_mul_eq_sum_rowFactor_coherency]
  simp only [Fin.sum_univ_two]
  rw [krausAct_sum]
  have h0 := krausContraction_intensity_le K (rowFactor B 0) hK
  have h1 := krausContraction_intensity_le K (rowFactor B 1) hK
  have hsum :
      coherencyIntensity (krausAct K (rowFactor B 0).toCoherency) +
        coherencyIntensity (krausAct K (rowFactor B 1).toCoherency) ≤
      JonesVec.intensity (rowFactor B 0) + JonesVec.intensity (rowFactor B 1) := by
    rw [krausAct_trace_pure_eq, krausAct_trace_pure_eq]
    exact add_le_add h0 h1
  simpa [coherencyIntensity, Matrix.trace_add, hB,
    conjTranspose_mul_eq_sum_rowFactor_coherency] using hsum

/-- The generic Mueller image is trace-nonincreasing on every physical Stokes
input whenever its finite Kraus witness is contractive. -/
theorem genericInducedMueller_act_s0_le
    {r : ℕ} (K : KrausFamily r) (s : Stokes)
    (hs : s.Physical) (hK : KrausContraction K) :
    ((genericInducedMueller K).act s).s0 ≤ s.s0 := by
  have hC : s.toCoherency.PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s).2 hs
  have htrace := krausAct_trace_posSemidef_le K s.toCoherency hC hK
  rw [← genericInducedMueller_act_toCoherency K s] at htrace
  simpa [coherencyIntensity, Stokes.toCoherency_trace] using htrace

end MuellerEnsemble
end LeanPolar
