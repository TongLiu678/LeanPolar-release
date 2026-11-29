module

public import LeanPolar.Verification.MuellerConeCertificateAdapters
public import LeanPolar.Examples.MuellerCovarianceFixtures
public meta import LeanPolar.Verification.MuellerConeCertificateAdapters

/-!
# Executable Mueller interval `LDLᴴ` certificate checks

The accepted fixture is the convention-sensitive `diag(1,i)` quarter-wave
Mueller coordinate matrix plus an isotropic covariance floor.  Its covariance
matrix is positive definite, while retaining the imaginary off-diagonal sign
that detects an `S3` convention flip.

All matrices in this file are tiny exact fixtures.  They are checker tests,
not camera, calibration, dataset, runtime or device-validation evidence.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace MuellerIntervalLDLHChecks

def zeroBits : ℕ := 0
def oneBits : ℕ := 4607182418800017408
def negativeOneBits : ℕ := 13830554455654793216
def fiveBits : ℕ := 4617315517961601024

/-- Mueller coordinates for `quarterWavePlus` plus the coordinate whose
covariance image is the `4 x 4` identity. -/
def quarterWavePlusWithFloorBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then fiveBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if i.val = 2 ∧ j.val = 3 then negativeOneBits
    else if i.val = 3 ∧ j.val = 2 then oneBits
    else zeroBits

def acceptedData : Binary64MuellerIntervalData where
  targetLowerBits := quarterWavePlusWithFloorBits
  targetUpperBits := quarterWavePlusWithFloorBits
  witnessBits := quarterWavePlusWithFloorBits

/-- Recompute a canonical recursive trace from a box.  This definition is an
untrusted fixture convenience: `Valid` independently checks every field. -/
def canonicalComplexIntervalLDLHTrace : (n : Nat) →
    RationalComplexMatrixBox (SchurIndex n) → ComplexIntervalLDLHTrace n
  | 0, _box => .nil
  | n + 1, box =>
      let pivot := (box (Sum.inl ()) (Sum.inl ())).re
      let multipliers : SchurIndex n → RationalComplexInterval :=
        fun i => (box (Sum.inr i) (Sum.inl ())).divPositive pivot
      let schurBox : RationalComplexMatrixBox (SchurIndex n) :=
        fun i j =>
          (box (Sum.inr i) (Sum.inr j)).sub
            (complexSchurCorrection pivot multipliers i j)
      .step pivot multipliers schurBox
        (canonicalComplexIntervalLDLHTrace n schurBox)

def acceptedCertificate : MuellerIntervalLDLHCertificate :=
  let mapped := muellerBoxToCoherencyBox acceptedData.targetBox
  let permuted := mapped.submatrix schurIndexRank schurIndexRank
  {
    sourceHash := expectedMuellerIntervalLDLHSourceHash
    data := acceptedData
    permutation := schurIndexRank
    inversePermutation := finToSchurIndex
    trace := canonicalComplexIntervalLDLHTrace 4 permuted
    producerVersion := "lean-fixture-task12-v1"
    inputArtifactHash :=
      "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
    producerArtifactHash :=
      "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
    producerArithmetic := expectedMuellerIntervalLDLHArithmetic
  }

def staleCertificate : MuellerIntervalLDLHCertificate :=
  { acceptedCertificate with sourceHash :=
      "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc" }

/-- Change the first pivot while retaining all other producer-supplied trace
data.  The checker must reject because it recomputes the pivot. -/
def tamperedTrace : ComplexIntervalLDLHTrace 4 :=
  match acceptedCertificate.trace with
  | .step _pivot multipliers schurBox tail =>
      .step (RationalInterval.point 0) multipliers schurBox tail
  | .zeroStep pivot tailBox tail =>
      .zeroStep { pivot with lower := pivot.lower + 1 } tailBox tail

def tamperedCertificate : MuellerIntervalLDLHCertificate :=
  { acceptedCertificate with trace := tamperedTrace }

def emptyUpperBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then oneBits
    else quarterWavePlusWithFloorBits i j

/-- The `(0,0)` lower endpoint decodes to `5`, while its upper endpoint
decodes to `1`; this is deliberately empty. -/
def emptyData : Binary64MuellerIntervalData where
  targetLowerBits := quarterWavePlusWithFloorBits
  targetUpperBits := emptyUpperBits
  witnessBits := quarterWavePlusWithFloorBits

def emptyCertificate : MuellerIntervalLDLHCertificate :=
  { acceptedCertificate with data := emptyData }

def invalidPermutationCertificate : MuellerIntervalLDLHCertificate :=
  { acceptedCertificate with permutation := fun _ => 0 }

def allZeroMuellerBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun _ _ => zeroBits

def allZeroMuellerData : Binary64MuellerIntervalData where
  targetLowerBits := allZeroMuellerBits
  targetUpperBits := allZeroMuellerBits
  witnessBits := allZeroMuellerBits

/-- A syntactically zero-aware trace for the all-zero mapped covariance box.
It is valid for the direct complex schema-v2 semantics, but the frozen Mueller
schema-v1 wrapper must reject it because that wrapper remains strict-only. -/
def allZeroComplexIntervalLDLHTrace : (n : Nat) →
    ComplexIntervalLDLHTrace n
  | 0 => .nil
  | n + 1 =>
      .zeroStep (RationalInterval.point 0)
        (fun _ _ => RationalComplexInterval.zeroPoint)
        (allZeroComplexIntervalLDLHTrace n)

def zeroStepMuellerV1Certificate : MuellerIntervalLDLHCertificate :=
  { acceptedCertificate with
    data := allZeroMuellerData
    trace := allZeroComplexIntervalLDLHTrace 4 }

/-- Exact binary64 coordinates of the convention-sensitive pure quarter-wave
fixture, without the positive covariance floor used by `acceptedCertificate`.
Its covariance is the singular rank-one boundary fixture identified in
`MuellerCovarianceFixtures`. -/
def pureQuarterWavePlusBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then oneBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if i.val = 2 ∧ j.val = 3 then negativeOneBits
    else if i.val = 3 ∧ j.val = 2 then oneBits
    else zeroBits

def pureQuarterWaveBoundaryData : Binary64MuellerIntervalData where
  targetLowerBits := pureQuarterWavePlusBits
  targetUpperBits := pureQuarterWavePlusBits
  witnessBits := pureQuarterWavePlusBits

/-- Build the canonical untrusted trace for a point-valued Mueller payload.
The checker still recomputes the covariance box and every trace field. -/
def pointCertificateFromData (data : Binary64MuellerIntervalData) :
    MuellerIntervalLDLHCertificate :=
  let mapped := muellerBoxToCoherencyBox data.targetBox
  let permuted := mapped.submatrix schurIndexRank schurIndexRank
  { acceptedCertificate with
    data := data
    trace := canonicalComplexIntervalLDLHTrace 4 permuted }

def pureQuarterWaveBoundaryCertificate : MuellerIntervalLDLHCertificate :=
  pointCertificateFromData pureQuarterWaveBoundaryData

/-- The boundary payload decodes to the same convention-sensitive pure QWP
used by the direct covariance fixture. -/
theorem pureQuarterWaveBoundary_witness_eq_fixture :
    pureQuarterWaveBoundaryData.witnessReal =
      MuellerCovarianceFixtures.quarterWavePlus := by
  have hone : binary64ToRat oneBits = 1 := by
    norm_num [oneBits, binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus]
  have hneg : binary64ToRat negativeOneBits = -1 := by
    norm_num [negativeOneBits, binary64ToRat, binary64MagnitudeRat,
      binary64SignThreshold, binary64ExponentField, binary64FractionField,
      binary64FractionModulus, binary64ExponentModulus]
  have hzero : binary64ToRat zeroBits = 0 := by
    norm_num [zeroBits, binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pureQuarterWaveBoundaryData,
      Binary64MuellerIntervalData.witnessReal,
      Binary64MuellerIntervalData.witness, binary64MatrixToRat,
      pureQuarterWavePlusBits, hone, hneg, hzero,
      MuellerCovarianceFixtures.quarterWavePlus]

/-- The exact pure-QWP covariance is PSD but singular, so this deliberately
strict-pivot checker returns non-acceptance/unknown rather than a false unsafe
classification. -/
theorem pureQuarterWaveBoundary_rejected_by_strict_pivots :
    MuellerIntervalLDLHCertificateChecker.check
      pureQuarterWaveBoundaryCertificate = false := by
  native_decide

/-- An original real Mueller point whose covariance image is `-(1/4) I`. -/
def negativeIntensityBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j => if i.val = 0 ∧ j.val = 0 then negativeOneBits else zeroBits

def negativeIntensityData : Binary64MuellerIntervalData where
  targetLowerBits := negativeIntensityBits
  targetUpperBits := negativeIntensityBits
  witnessBits := negativeIntensityBits

def negativeIntensityCertificate : MuellerIntervalLDLHCertificate :=
  pointCertificateFromData negativeIntensityData

noncomputable def negativeIntensityMueller : MuellerMatrix :=
  !![-(1 : ℝ), 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

theorem negativeIntensity_witness_eq_fixture :
    negativeIntensityData.witnessReal = negativeIntensityMueller := by
  have hneg : binary64ToRat negativeOneBits = -1 := by
    norm_num [negativeOneBits, binary64ToRat, binary64MagnitudeRat,
      binary64SignThreshold, binary64ExponentField, binary64FractionField,
      binary64FractionModulus, binary64ExponentModulus]
  have hzero : binary64ToRat zeroBits = 0 := by
    norm_num [zeroBits, binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negativeIntensityData, Binary64MuellerIntervalData.witnessReal,
      Binary64MuellerIntervalData.witness, binary64MatrixToRat,
      negativeIntensityBits, hneg, hzero, negativeIntensityMueller]

/-- Semantic audit of the unsafe fixture: its covariance has a negative
quadratic form on the first coordinate vector. -/
theorem negativeIntensityMueller_not_covarianceAdmissible :
    ¬ negativeIntensityMueller.CovarianceAdmissible := by
  intro h
  have hdiag := h.dotProduct_mulVec_nonneg
    (fun i : Fin 4 => if i = 0 then (1 : ℂ) else 0)
  norm_num [negativeIntensityMueller, MuellerMatrix.CovarianceAdmissible,
    muellerToCoherency, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at hdiag
  rw [Complex.le_def] at hdiag
  norm_num at hdiag

/-- The strict checker rejects a point certificate whose original Mueller
payload is independently shown above to be covariance-inadmissible. -/
theorem negativeIntensityCertificate_rejected :
    MuellerIntervalLDLHCertificateChecker.check
      negativeIntensityCertificate = false := by
  native_decide

example : MuellerIntervalLDLHCertificateChecker.check acceptedCertificate = true := by
  native_decide

example : MuellerIntervalLDLHCertificateChecker.check staleCertificate = false := by
  native_decide

example : MuellerIntervalLDLHCertificateChecker.check tamperedCertificate = false := by
  native_decide

example : MuellerIntervalLDLHCertificateChecker.check emptyCertificate = false := by
  native_decide

example :
    MuellerIntervalLDLHCertificateChecker.check invalidPermutationCertificate = false := by
  native_decide

/-- Regression guard: adding `zeroStep` to the shared complex trace does not
silently broaden the frozen Mueller schema-v1 certificate language. -/
example :
    MuellerIntervalLDLHCertificateChecker.check zeroStepMuellerV1Certificate = false := by
  native_decide

example : ConeCertificateChecker.check muellerIntervalLDLHConeCertificateDecision
    acceptedCertificate = true := by
  native_decide

/-- Paper-facing generic consequence through the common cone-certificate
kernel.  The conclusion is covariance-cone membership only. -/
theorem accepted_common_adapter_nonempty_and_sound :
    (∃ M, MuellerMatrixInBox M acceptedCertificate.data.targetBox) ∧
      ∀ M, MuellerMatrixInBox M acceptedCertificate.data.targetBox →
        M ∈ muellerCovarianceAdmissibleCone := by
  have hCheck : ConeCertificateChecker.check
      muellerIntervalLDLHConeCertificateDecision acceptedCertificate = true := by
    native_decide
  constructor
  · exact ConeCertificateChecker.nonempty_of_check
      (spec := muellerIntervalLDLHConeCertificateSpec) hCheck
  · intro M hContains
    exact ConeCertificateChecker.mem_cone_of_check
      (spec := muellerIntervalLDLHConeCertificateSpec) hCheck hContains

end MuellerIntervalLDLHChecks

end Verification

end LeanPolar
