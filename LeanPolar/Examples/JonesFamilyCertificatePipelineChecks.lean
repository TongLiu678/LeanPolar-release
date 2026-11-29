module

public import LeanPolar.Verification.JonesQuarterWaveFamilyCertificate
public meta import LeanPolar.Verification.JonesQuarterWaveFamilyCertificate

/-!
# Jones-origin family certificate pipeline checks

These checks lock the exact path from two Jones retarders through induced
Mueller matrices, binary64-encoded in-Lean point certificates, a certified finite
convex family, and ideal full-Stokes measurement/reconstruction.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace JonesQuarterWaveFamilyCertificateChecks

open JonesQuarterWaveFamilyCertificate

theorem plusCertificate_accepts :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check plusCertificate = true := by
  native_decide

theorem minusCertificate_accepts :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check minusCertificate = true := by
  native_decide

theorem familyCertificate_accepts :
    FiniteHullCertificateChecker.check
      muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
        true := by
  native_decide

theorem family_nonempty_and_covarianceAdmissible :
    (convexHull ℝ
      (familyCertificate.vertexSet
        muellerZeroAwareIntervalLDLHCertificatePointSpec)).Nonempty ∧
      convexHull ℝ
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec) ⊆
        muellerCovarianceAdmissibleCone :=
  family_nonempty_and_covarianceAdmissible_of_check familyCertificate_accepts

theorem familyMueller_covarianceAdmissible (t : MixingParameter) :
    (familyMueller t).CovarianceAdmissible :=
  familyMueller_covarianceAdmissible_of_check familyCertificate_accepts t

theorem family_pipeline_certified (t : MixingParameter) :
    CertifiedFamilyMember t :=
  family_pipeline_certified_of_check familyCertificate_accepts t

theorem jonesFamilyCertificate_fullStokes_chain :
    plusCertificate.data.witnessReal ≠
        minusCertificate.data.witnessReal ∧
      ∀ t : MixingParameter, CertifiedFamilyMember t :=
  jonesFamilyCertificate_fullStokes_chain_of_check familyCertificate_accepts

example :
    JonesMat.actStokes JonesMat.quarterWavePlus Stokes.diagonal =
      Stokes.rightCircular :=
  JonesMat.quarterWavePlus_diagonal

example :
    JonesMat.actStokes JonesMat.quarterWaveMinus Stokes.diagonal =
      Stokes.leftCircular :=
  JonesMat.quarterWaveMinus_diagonal

example :
    plusCertificate.data.witnessReal =
      inducedMueller JonesMat.quarterWavePlus :=
  plus_witness_eq_inducedMueller

example :
    minusCertificate.data.witnessReal =
      inducedMueller JonesMat.quarterWaveMinus :=
  minus_witness_eq_inducedMueller
example :
    plusCertificate.data.witnessReal ≠ minusCertificate.data.witnessReal :=
  endpointWitnesses_distinct

example :
    inducedMueller JonesMat.quarterWavePlus ≠
      inducedMueller JonesMat.quarterWaveMinus :=
  family_endpoints_distinct


example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check plusCertificate = true :=
  plusCertificate_accepts

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check minusCertificate = true :=
  minusCertificate_accepts

example :
    FiniteHullCertificateChecker.check
      muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
        true :=
  familyCertificate_accepts

example :
    And
      (convexHull Real
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec)).Nonempty
      (Set.Subset
        (convexHull Real
          (familyCertificate.vertexSet
            muellerZeroAwareIntervalLDLHCertificatePointSpec))
        muellerCovarianceAdmissibleCone) :=
  family_nonempty_and_covarianceAdmissible

example (t : MixingParameter) :
    familyMueller t =
      (familyCoordinates t).point
        muellerZeroAwareIntervalLDLHCertificatePointSpec :=
  familyMueller_eq_barycentricPoint t

example (t : MixingParameter) :
    familyMueller t =
      t.1 • inducedMueller JonesMat.quarterWavePlus +
        (1 - t.1) • inducedMueller JonesMat.quarterWaveMinus :=
  familyMueller_eq_weighted t

example (t : MixingParameter) :
    familyMueller t ∈
      convexHull ℝ
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec) :=
  familyMueller_mem_convexHull t

example (t : MixingParameter) :
    (familyMueller t).CovarianceAdmissible :=
  familyMueller_covarianceAdmissible t

example (t : MixingParameter) :
    familyOutput t = (familyMueller t).act Stokes.diagonal :=
  familyOutput_eq_action t

example (t : MixingParameter) :
    familyOutput t =
      t.1 • Stokes.rightCircular +
        (1 - t.1) • Stokes.leftCircular :=
  familyOutput_eq_circularInterpolation t

example :
    familyMueller plusParameter = inducedMueller JonesMat.quarterWavePlus :=
  familyMueller_plusParameter

example :
    familyMueller minusParameter = inducedMueller JonesMat.quarterWaveMinus :=
  familyMueller_minusParameter

example :
    familyOutput plusParameter = Stokes.rightCircular :=
  familyOutput_plusParameter

example :
    familyOutput minusParameter = Stokes.leftCircular :=
  familyOutput_minusParameter

example (t : MixingParameter) :
    (familyOutput t).Physical :=
  familyOutput_physical t

example (t : MixingParameter) :
    IdealFullStokes.reconstruct
        (JonesMat.sixAnalyzerJonesMeasure (familyOutput t)) =
      familyOutput t :=
  familyOutput_reconstruct t

example (t : MixingParameter) :
    CertifiedFamilyMember t :=
  family_pipeline_certified t

example :
    plusCertificate.data.witnessReal ≠
        minusCertificate.data.witnessReal ∧
      ∀ t : MixingParameter, CertifiedFamilyMember t :=
  jonesFamilyCertificate_fullStokes_chain

end JonesQuarterWaveFamilyCertificateChecks

end Verification

end LeanPolar
