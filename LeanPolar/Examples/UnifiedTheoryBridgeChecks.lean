module

import LeanPolar.UnifiedTheory
import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace LeanPolar

open scoped MatrixOrder
open scoped ComplexOrder

namespace MaxwellBridge

open _root_.Electromagnetism

/- A compile-time smoke theorem that uses all four concrete Maxwell laws. -/
example (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    (∇ ⬝ (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.electricField
      𝓕.c t) x =
      (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).current.chargeDensity
        𝓕.c t x / 𝓕.ε₀ := by
  exact harmonicWaveXMaxwellWitness_gauss_electric 𝓕 k E₀ φ hk t x

example {medium : GeneralBianisotropicMedium} {omega : ℝ}
    {k : ComplexSpatialVector}
    (wave : GeneralBianisotropicPlaneWave medium omega k)
    (homega : omega ≠ 0) :
    (GeneralBianisotropicPlaneWaveFull.ofPlaneWave wave homega).toPlaneWave =
      wave := by
  exact GeneralBianisotropicPlaneWaveFull.ofPlaneWave_toPlaneWave wave homega

end MaxwellBridge

namespace JonesPassivity

example (J : JonesMat) :
    JonesMat.IsPassive J ↔ JonesMat.IsIntensityNonincreasing J := by
  exact JonesMat.isPassive_iff_isIntensityNonincreasing J

end JonesPassivity

namespace ParameterizedAnalyzer

example (s : Stokes) :
    JonesMat.parameterizedSixAnalyzerMeasure s =
      JonesMat.sixAnalyzerJonesMeasure s := by
  exact JonesMat.parameterizedSixAnalyzerMeasure_eq_projector_measure s

example (s : Stokes) :
    IdealFullStokes.reconstruct
        (JonesMat.parameterizedSixAnalyzerMeasure s) = s := by
  exact JonesMat.parameterizedSixAnalyzerMeasure_reconstruct s

example (s : Stokes) :
    JonesMat.parameterizedSixAnalyzerMeasure s =
      IdealSixAnalyzer.measure s := by
  exact JonesMat.parameterizedSixAnalyzerMeasure_eq_ideal s

end ParameterizedAnalyzer

open MuellerEnsemble

namespace KrausChannel

example (r : ℕ) (K : KrausFamily r) :
    GeneralKrausCompletelyPositive K := by
  exact generalKrausCompletelyPositive K

example (K : JonesEnsemble) : KrausCompletelyPositive K := by
  exact finiteJonesEnsemble_krausCompletelyPositive K

example (K : JonesEnsemble) (C : Coherency) :
    krausAct K C = actCoherency K C := by
  exact fourTermKrausAct_eq_actCoherency K C

example (K : JonesEnsemble) (C : Coherency) (hC : C.PosSemidef) :
    (krausAct K C).PosSemidef := by
  exact krausAct_posSemidef K C hC

example (r : ℕ) (K : KrausFamily r) :
    (genericInducedMueller K).CovarianceAdmissible := by
  exact genericInducedMueller_covarianceAdmissible K

example {M : MuellerMatrix} (hM : KrausMuellerRepresentable M) :
    M.CovarianceAdmissible := by
  exact hM.covarianceAdmissible

example {M : MuellerMatrix} (hM : KrausMuellerRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r),
      GeneralKrausCompletelyPositive K := by
  exact hM.completelyPositive

example (M : MuellerMatrix) :
    KrausMuellerRepresentable M ↔ M.CovarianceAdmissible := by
  exact krausMuellerRepresentable_iff_covarianceAdmissible M

example {M : MuellerMatrix} (hM : M.CovarianceAdmissible) :
    KrausMuellerRepresentable M := by
  exact krausMuellerRepresentable_of_covarianceAdmissible hM

example (r : ℕ) (K : KrausFamily r) (s : Stokes) :
    ((genericInducedMueller K).act s).toCoherency =
      krausAct K s.toCoherency := by
  exact genericInducedMueller_act_toCoherency K s

example (r : ℕ) (K : KrausFamily r) (ψ : JonesVec)
    (hK : KrausContraction K) :
    coherencyIntensity (krausAct K ψ.toCoherency) ≤
      coherencyIntensity ψ.toCoherency := by
  rw [krausAct_trace_pure_eq]
  simpa only [coherencyIntensity_toCoherency] using
    krausContraction_intensity_le K ψ hK

example (r : ℕ) (K : KrausFamily r) (C : Coherency)
    (hC : C.PosSemidef) (hK : KrausContraction K) :
    coherencyIntensity (krausAct K C) ≤ coherencyIntensity C := by
  exact krausAct_trace_posSemidef_le K C hC hK

example (r : ℕ) (K : KrausFamily r) (s : Stokes)
    (hs : s.Physical) (hK : KrausContraction K) :
    ((genericInducedMueller K).act s).s0 ≤ s.s0 := by
  exact genericInducedMueller_act_s0_le K s hs hK

example {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    M.CovarianceAdmissible := by
  exact hM.covarianceAdmissible

example {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r),
      GeneralKrausCompletelyPositive K := by
  exact hM.completelyPositive

example {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C := by
  exact hM.trace_nonincreasing C hC

example {M : MuellerMatrix} (hM : ContractiveKrausRepresentable M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 := by
  exact hM.act_s0_le s hs

end KrausChannel

namespace MuellerEnsemble

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    ∃ w K,
      M = weightedInducedMueller w K ∧
        WeightedKrausCompletelyPositive w K := by
  exact FiniteOperationallyPhysical.exists_representation_and_completelyPositive hM

example (w : EnsembleWeights) (K : JonesEnsemble) (C : Coherency)
    (hC : C.PosSemidef) (hw_nonneg : ∀ i, 0 ≤ w i)
    (hw_total : (∑ i, w i) ≤ 1) (hK : IsPassiveEnsemble K) :
    coherencyIntensity (weightedActCoherency w K C) ≤
      coherencyIntensity C := by
  exact weightedActCoherency_trace_posSemidef_le w K C hC hw_nonneg hw_total hK

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C := by
  exact FiniteOperationallyPhysical.act_trace_nonincreasing_mixed hM C hC

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 := by
  exact FiniteOperationallyPhysical.act_s0_le hM s hs

example (w : EnsembleWeights) (K : JonesEnsemble)
    (hw : ∀ i, 0 ≤ w i) :
    (weightedEnsembleChoi w K).PosSemidef := by
  exact weightedEnsembleChoi_posSemidef w K hw

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    ∃ w K,
      muellerToCoherency M = weightedEnsembleChoi w K ∧
        (weightedEnsembleChoi w K).PosSemidef := by
  rcases hM with ⟨witness⟩
  exact FiniteOperationalWitness.choi_representation witness

example (M : MuellerMatrix) :
    CovarianceRepresentable M ↔ M.CovarianceAdmissible := by
  exact covarianceRepresentable_iff_covarianceAdmissible M

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    CovarianceRepresentable M := by
  exact finiteOperationallyPhysical_implies_covarianceRepresentable hM

example (w : EnsembleWeights) (K : JonesEnsemble) (ψ : JonesVec)
    (hC : WeightedContraction w K) :
    weightedEnsembleIntensity w K ψ ≤ JonesVec.intensity ψ := by
  exact weightedContraction_intensity_le w K ψ hC

example {J : JonesMat} (hJ : JonesMat.IsLossless J)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity (JonesMat.actCoherency J C) =
      coherencyIntensity C := by
  exact lossless_actCoherency_trace_eq hJ C hC

example {J : JonesMat} (hJ : JonesMat.IsPassive J)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity (JonesMat.actCoherency J C) ≤
      coherencyIntensity C := by
  exact passive_actCoherency_trace_le hJ C hC

end MuellerEnsemble
end LeanPolar
