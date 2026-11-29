module

public import LeanPolar.Verification.MuellerConeCertificateAdapters
public import LeanPolar.Verification.MuellerIntervalLDLHCertificate
public import LeanPolar.Examples.MuellerCovarianceFixtures
public meta import LeanPolar.Verification.MuellerConeCertificateAdapters

/-!
# Task 13C Mueller zero-aware schema-v2 certificate checks

These fixtures exercise the versioned Mueller zero-aware checker, the common
cone adapter, and frozen schema-v1 rejection compatibility.  Every matrix is
an exact binary64 point payload; they are checker tests, not device or dataset
validation evidence.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace Task13CMuellerZeroAwareChecks

def zeroBits : ℕ := 0
def oneBits : ℕ := 4607182418800017408
def negativeOneBits : ℕ := 13830554455654793216
def fiveBits : ℕ := 4617315517961601024

def quarterWavePlusWithFloorBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then fiveBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if i.val = 2 ∧ j.val = 3 then negativeOneBits
    else if i.val = 3 ∧ j.val = 2 then oneBits
    else zeroBits

def pureQuarterWavePlusBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then oneBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if i.val = 2 ∧ j.val = 3 then negativeOneBits
    else if i.val = 3 ∧ j.val = 2 then oneBits
    else zeroBits

def allZeroMuellerBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun _ _ => zeroBits

def negativeIntensityBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then negativeOneBits else zeroBits

/-- Recompute a zero-aware trace from a mapped covariance box.  This is an
untrusted fixture convenience; `Valid` independently checks every field. -/
def zeroAwareComplexIntervalLDLHTrace : (n : Nat) →
    RationalComplexMatrixBox (SchurIndex n) → ComplexIntervalLDLHTrace n
  | 0, _box => .nil
  | n + 1, box =>
      let pivot := (box (Sum.inl ()) (Sum.inl ())).re
      if pivot.lower = 0 ∧ pivot.upper = 0 then
        let tailBox : RationalComplexMatrixBox (SchurIndex n) :=
          fun i j => box (Sum.inr i) (Sum.inr j)
        .zeroStep pivot tailBox (zeroAwareComplexIntervalLDLHTrace n tailBox)
      else
        let multipliers : SchurIndex n → RationalComplexInterval :=
          fun i => (box (Sum.inr i) (Sum.inl ())).divPositive pivot
        let schurBox : RationalComplexMatrixBox (SchurIndex n) :=
          fun i j =>
            (box (Sum.inr i) (Sum.inr j)).sub
              (complexSchurCorrection pivot multipliers i j)
        .step pivot multipliers schurBox
          (zeroAwareComplexIntervalLDLHTrace n schurBox)

def pointData (bits : Matrix (Fin 4) (Fin 4) ℕ) :
    Binary64MuellerZeroAwareIntervalData where
  targetLowerBits := bits
  targetUpperBits := bits
  witnessBits := bits

def pointCertificateFromBits (bits : Matrix (Fin 4) (Fin 4) ℕ) :
    MuellerZeroAwareIntervalLDLHCertificate :=
  let data := pointData bits
  let mapped := muellerBoxToCoherencyBox data.targetBox
  let permuted := mapped.submatrix schurIndexRank schurIndexRank
  {
    sourceHash := expectedMuellerZeroAwareIntervalLDLHSourceHash
    data := data
    permutation := schurIndexRank
    inversePermutation := finToSchurIndex
    trace := zeroAwareComplexIntervalLDLHTrace 4 permuted
    producerVersion := "lean-fixture-task13c-v2"
    inputArtifactHash :=
      "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    producerArtifactHash :=
      "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    producerArithmetic := expectedMuellerZeroAwareIntervalLDLHArithmetic
  }

def acceptedFloorCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  pointCertificateFromBits quarterWavePlusWithFloorBits

def allZeroCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  pointCertificateFromBits allZeroMuellerBits

def pureQuarterWaveBoundaryCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  pointCertificateFromBits pureQuarterWavePlusBits

def negativeIntensityCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  pointCertificateFromBits negativeIntensityBits

def staleCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  { acceptedFloorCertificate with
    sourceHash :=
      "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc" }

def tamperedTrace : ComplexIntervalLDLHTrace 4 :=
  match acceptedFloorCertificate.trace with
  | .step _pivot multipliers schurBox tail =>
      .step (RationalInterval.point 0) multipliers schurBox tail
  | .zeroStep pivot tailBox tail =>
      .zeroStep { pivot with lower := pivot.lower + 1 } tailBox tail

def tamperedCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  { acceptedFloorCertificate with trace := tamperedTrace }

/-- Lift the schema-v2 all-zero payload into the frozen schema-v1 wrapper with
the same zero-aware trace.  Schema v1 must reject it. -/
def v1WrappedAllZeroCertificate : MuellerIntervalLDLHCertificate :=
  let v2 := allZeroCertificate
  {
    sourceHash := expectedMuellerIntervalLDLHSourceHash
    data := {
      targetLowerBits := v2.data.targetLowerBits
      targetUpperBits := v2.data.targetUpperBits
      witnessBits := v2.data.witnessBits
    }
    permutation := v2.permutation
    inversePermutation := v2.inversePermutation
    trace := v2.trace
    producerVersion := v2.producerVersion
    inputArtifactHash := v2.inputArtifactHash
    producerArtifactHash := v2.producerArtifactHash
    producerArithmetic := expectedMuellerIntervalLDLHArithmetic
  }

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check acceptedFloorCertificate = true := by
  native_decide

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check allZeroCertificate = true := by
  native_decide

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check
      pureQuarterWaveBoundaryCertificate = true := by
  native_decide

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check staleCertificate = false := by
  native_decide

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check tamperedCertificate = false := by
  native_decide

example :
    MuellerZeroAwareIntervalLDLHCertificateChecker.check
      negativeIntensityCertificate = false := by
  native_decide

/-- Frozen schema-v1 compatibility: zero-aware traces must not silently broaden
the legacy Mueller wrapper. -/
example :
    MuellerIntervalLDLHCertificateChecker.check v1WrappedAllZeroCertificate = false := by
  native_decide

example :
    ConeCertificateChecker.check muellerZeroAwareIntervalLDLHConeCertificateDecision
      acceptedFloorCertificate = true := by
  native_decide

theorem accepted_common_adapter_nonempty_and_sound :
    (∃ M, MuellerMatrixInBox M acceptedFloorCertificate.data.targetBox) ∧
      ∀ M, MuellerMatrixInBox M acceptedFloorCertificate.data.targetBox →
        M ∈ muellerCovarianceAdmissibleCone := by
  have hCheck : ConeCertificateChecker.check
      muellerZeroAwareIntervalLDLHConeCertificateDecision acceptedFloorCertificate = true := by
    native_decide
  constructor
  · exact ConeCertificateChecker.nonempty_of_check
      (spec := muellerZeroAwareIntervalLDLHConeCertificateSpec) hCheck
  · intro M hContains
    exact ConeCertificateChecker.mem_cone_of_check
      (spec := muellerZeroAwareIntervalLDLHConeCertificateSpec) hCheck hContains

theorem allZero_checker_implies_covarianceAdmissible :
    (∀ M, MuellerMatrixInBox M allZeroCertificate.data.targetBox →
      M.CovarianceAdmissible) := by
  intro M hContains
  exact MuellerZeroAwareIntervalLDLHCertificateChecker.check_covarianceAdmissible
    (certificate := allZeroCertificate) (by native_decide) hContains

end Task13CMuellerZeroAwareChecks

end Verification

end LeanPolar
