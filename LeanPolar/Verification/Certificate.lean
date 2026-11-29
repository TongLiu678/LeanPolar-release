module

public import LeanPolar.Reconstruction.ErrorBounds
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Exact-rational reconstruction certificates

This first certificate format is intentionally small: one pixel, the fixed
ideal four-analyzer model, exact rational arithmetic, and point intervals.  The
Python producer is untrusted; only the definitions and proofs in this module
and `Checker` belong to the trusted path.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Hash of the Lean exact-real measurement/reconstruction specification used
by this certificate version. -/
def expectedSourceHash : String :=
  "a6e964dfb32380755074639d87ab1ededf53fb534055faa6fffd0ef9e541d7e7"

/-- Hash of the shared ideal-model fixture and its channel/scaling convention. -/
def expectedModelHash : String :=
  "ccd6daed6d7e9590f30ba7f1b910e93e167bd1a718ddf7828f58a399602779c8"

/-- Arithmetic contract advertised by a certificate.  Only `exactRational` is
accepted by the first checker. -/
inductive ArithmeticSemantics where
  | exactRational
  | exactRealTheorem
  | float32Refinement
deriving DecidableEq, Repr

/-- A closed rational interval. -/
structure RationalInterval where
  lower : ℚ
  upper : ℚ
deriving DecidableEq, Repr

namespace RationalInterval

/-- Degenerate interval containing exactly one rational value. -/
def point (value : ℚ) : RationalInterval := ⟨value, value⟩

/-- The interval endpoints are in a valid order. -/
def Ordered (interval : RationalInterval) : Prop := interval.lower ≤ interval.upper

instance (interval : RationalInterval) : Decidable interval.Ordered := by
  unfold Ordered
  infer_instance

/-- The interval is a point enclosure. -/
def IsPoint (interval : RationalInterval) : Prop := interval.lower = interval.upper

instance (interval : RationalInterval) : Decidable interval.IsPoint := by
  unfold IsPoint
  infer_instance

end RationalInterval

abbrev RationalMeasurement := Fin 4 → ℚ
abbrev RationalCalibration := Matrix (Fin 4) (Fin 3) ℚ

/-- Four exact rational Stokes coordinates. -/
structure RationalStokes where
  s0 : ℚ
  s1 : ℚ
  s2 : ℚ
  s3 : ℚ
deriving DecidableEq, Repr

namespace RationalStokes

def linearCoordinates (s : RationalStokes) : Fin 3 → ℚ := ![s.s0, s.s1, s.s2]

/-- Exact embedding of rational coordinates into Lean's real-valued Stokes type. -/
def toReal (s : RationalStokes) : Stokes :=
  ⟨(s.s0 : ℝ), (s.s1 : ℝ), (s.s2 : ℝ), (s.s3 : ℝ)⟩

end RationalStokes

/-- Exact rational form of the fixed `0°,45°,90°,135°` modulation matrix. -/
def idealModulation : RationalCalibration := !![
  (1 / 2 : ℚ),  (1 / 2 : ℚ),  0;
  (1 / 2 : ℚ),  0,            (1 / 2 : ℚ);
  (1 / 2 : ℚ), -(1 / 2 : ℚ),  0;
  (1 / 2 : ℚ),  0,           -(1 / 2 : ℚ)
]

/-- Exact rational ideal measurement. -/
def idealMeasure (s : RationalStokes) : RationalMeasurement :=
  Matrix.mulVec idealModulation s.linearCoordinates

/-- Exact rational closed-form inverse. -/
def idealReconstruct (measurement : RationalMeasurement) : RationalStokes :=
  ⟨measurement 0 + measurement 2,
    measurement 0 - measurement 2,
    measurement 1 - measurement 3,
    0⟩

/-- Stokes-cone margin `S₀²-S₁²-S₂²-S₃²`. -/
def physicalityMargin (s : RationalStokes) : ℚ :=
  s.s0 ^ 2 - s.s1 ^ 2 - s.s2 ^ 2 - s.s3 ^ 2

/-- Complete four-coordinate exact-rational `L¹` error. -/
def l1Error (estimate truth : RationalStokes) : ℚ :=
  |estimate.s0 - truth.s0| + |estimate.s1 - truth.s1| +
    |estimate.s2 - truth.s2| + |estimate.s3 - truth.s3|

/-- Re-measurement residual for one exact rational input. -/
def residual (measurement : RationalMeasurement) : RationalMeasurement :=
  fun channel => idealMeasure (idealReconstruct measurement) channel - measurement channel

/-- Maximum absolute residual over the four fixed channels. -/
def residualLInf (measurement : RationalMeasurement) : ℚ :=
  max |residual measurement 0|
    (max |residual measurement 1|
      (max |residual measurement 2| |residual measurement 3|))

/-- Exact embedding of a rational measurement into the real measurement type. -/
def measurementToReal (measurement : RationalMeasurement) : LinearMeasurement :=
  fun channel => (measurement channel : ℝ)

/-- Required proof-carrying fields for the first checker.  Boxes are present to
make ordering and serialization explicit, but this exact-rational version only
accepts point boxes. -/
structure ReconstructionCertificate where
  sourceHash : String
  modelHash : String
  inputMeasurement : Fin 4 → RationalInterval
  calibration : Matrix (Fin 4) (Fin 3) RationalInterval
  noise : Fin 4 → RationalInterval
  truth : RationalStokes
  output : Fin 4 → RationalInterval
  physicalityMarginLower : ℚ
  measurementResidualUpper : ℚ
  reconstructionErrorUpper : ℚ
  arithmeticSemantics : ArithmeticSemantics
  producerVersion : String

namespace ReconstructionCertificate

def inputPoint (certificate : ReconstructionCertificate) : RationalMeasurement :=
  fun channel => (certificate.inputMeasurement channel).lower

def calibrationPoint (certificate : ReconstructionCertificate) : RationalCalibration :=
  fun channel coefficient => (certificate.calibration channel coefficient).lower

def noisePoint (certificate : ReconstructionCertificate) : RationalMeasurement :=
  fun channel => (certificate.noise channel).lower

def outputPoint (certificate : ReconstructionCertificate) : RationalStokes :=
  ⟨(certificate.output 0).lower,
    (certificate.output 1).lower,
    (certificate.output 2).lower,
    (certificate.output 3).lower⟩

/-- Exact specification enforced by the Boolean checker. -/
structure Valid (certificate : ReconstructionCertificate) : Prop where
  sourceHash : certificate.sourceHash = expectedSourceHash
  modelHash : certificate.modelHash = expectedModelHash
  semantics : certificate.arithmeticSemantics = .exactRational
  producerVersionNonempty : certificate.producerVersion ≠ ""
  inputOrdered : ∀ channel, (certificate.inputMeasurement channel).Ordered
  calibrationOrdered : ∀ channel coefficient,
    (certificate.calibration channel coefficient).Ordered
  noiseOrdered : ∀ channel, (certificate.noise channel).Ordered
  outputOrdered : ∀ coordinate, (certificate.output coordinate).Ordered
  inputPointIntervals : ∀ channel, (certificate.inputMeasurement channel).IsPoint
  calibrationPointIntervals : ∀ channel coefficient,
    (certificate.calibration channel coefficient).IsPoint
  noisePointIntervals : ∀ channel, (certificate.noise channel).IsPoint
  outputPointIntervals : ∀ coordinate, (certificate.output coordinate).IsPoint
  calibrationMatchesIdeal : ∀ channel coefficient,
    certificate.calibrationPoint channel coefficient = idealModulation channel coefficient
  noiseIsZero : ∀ channel, certificate.noisePoint channel = 0
  measurementMatchesTruth : ∀ channel,
    certificate.inputPoint channel = idealMeasure certificate.truth channel
  outputMatchesReconstruction :
    certificate.outputPoint = idealReconstruct certificate.inputPoint
  outputIntensityNonnegative : 0 ≤ certificate.outputPoint.s0
  physicalityMarginNonnegative : 0 ≤ certificate.physicalityMarginLower
  physicalityMarginBound :
    certificate.physicalityMarginLower ≤ physicalityMargin certificate.outputPoint
  measurementResidualUpperNonnegative : 0 ≤ certificate.measurementResidualUpper
  measurementResidualBound :
    residualLInf certificate.inputPoint ≤ certificate.measurementResidualUpper
  reconstructionErrorUpperNonnegative : 0 ≤ certificate.reconstructionErrorUpper
  reconstructionErrorBound :
    l1Error certificate.outputPoint certificate.truth ≤ certificate.reconstructionErrorUpper

/-- Proposition presented as decidable connectives for the executable checker.
`Valid` remains the readable proof object exposed to downstream theorems. -/
def Checkable (certificate : ReconstructionCertificate) : Prop :=
  certificate.sourceHash = expectedSourceHash ∧
  certificate.modelHash = expectedModelHash ∧
  certificate.arithmeticSemantics = .exactRational ∧
  certificate.producerVersion ≠ "" ∧
  (∀ channel, (certificate.inputMeasurement channel).Ordered) ∧
  (∀ channel coefficient, (certificate.calibration channel coefficient).Ordered) ∧
  (∀ channel, (certificate.noise channel).Ordered) ∧
  (∀ coordinate, (certificate.output coordinate).Ordered) ∧
  (∀ channel, (certificate.inputMeasurement channel).IsPoint) ∧
  (∀ channel coefficient, (certificate.calibration channel coefficient).IsPoint) ∧
  (∀ channel, (certificate.noise channel).IsPoint) ∧
  (∀ coordinate, (certificate.output coordinate).IsPoint) ∧
  (∀ channel coefficient,
    certificate.calibrationPoint channel coefficient = idealModulation channel coefficient) ∧
  (∀ channel, certificate.noisePoint channel = 0) ∧
  (∀ channel, certificate.inputPoint channel = idealMeasure certificate.truth channel) ∧
  certificate.outputPoint = idealReconstruct certificate.inputPoint ∧
  0 ≤ certificate.outputPoint.s0 ∧
  0 ≤ certificate.physicalityMarginLower ∧
  certificate.physicalityMarginLower ≤ physicalityMargin certificate.outputPoint ∧
  0 ≤ certificate.measurementResidualUpper ∧
  residualLInf certificate.inputPoint ≤ certificate.measurementResidualUpper ∧
  0 ≤ certificate.reconstructionErrorUpper ∧
  l1Error certificate.outputPoint certificate.truth ≤ certificate.reconstructionErrorUpper

/-- The decidable connective form and the readable structure carry exactly the
same claims. -/
theorem checkable_iff_valid {certificate : ReconstructionCertificate} :
    certificate.Checkable ↔ certificate.Valid := by
  constructor
  · intro h
    rcases h with
      ⟨hSource, hModel, hSemantics, hProducer, hInputOrdered,
        hCalibrationOrdered, hNoiseOrdered, hOutputOrdered, hInputPoint,
        hCalibrationPoint, hNoisePoint, hOutputPoint, hCalibrationIdeal,
        hNoiseZero, hMeasurement, hOutput, hIntensity, hMarginNonnegative,
        hMargin, hResidualNonnegative, hResidual, hErrorNonnegative, hError⟩
    exact ⟨hSource, hModel, hSemantics, hProducer, hInputOrdered,
      hCalibrationOrdered, hNoiseOrdered, hOutputOrdered, hInputPoint,
      hCalibrationPoint, hNoisePoint, hOutputPoint, hCalibrationIdeal,
      hNoiseZero, hMeasurement, hOutput, hIntensity, hMarginNonnegative,
      hMargin, hResidualNonnegative, hResidual, hErrorNonnegative, hError⟩
  · intro h
    exact ⟨h.sourceHash, h.modelHash, h.semantics, h.producerVersionNonempty,
      h.inputOrdered, h.calibrationOrdered, h.noiseOrdered, h.outputOrdered,
      h.inputPointIntervals, h.calibrationPointIntervals, h.noisePointIntervals,
      h.outputPointIntervals, h.calibrationMatchesIdeal, h.noiseIsZero,
      h.measurementMatchesTruth, h.outputMatchesReconstruction,
      h.outputIntensityNonnegative, h.physicalityMarginNonnegative,
      h.physicalityMarginBound, h.measurementResidualUpperNonnegative,
      h.measurementResidualBound, h.reconstructionErrorUpperNonnegative,
      h.reconstructionErrorBound⟩

/-- The checked rational output is a physical Stokes vector after exact
embedding into the reals. -/
theorem Valid.outputPhysical {certificate : ReconstructionCertificate}
    (valid : certificate.Valid) : certificate.outputPoint.toReal.Physical := by
  constructor
  · exact (Rat.cast_nonneg (K := ℝ)).2 valid.outputIntensityNonnegative
  · have hBound := valid.physicalityMarginBound
    have hMargin := valid.physicalityMarginNonnegative
    dsimp [physicalityMargin] at hBound
    have hCone :
        certificate.outputPoint.s1 ^ 2 + certificate.outputPoint.s2 ^ 2 +
            certificate.outputPoint.s3 ^ 2 ≤ certificate.outputPoint.s0 ^ 2 := by
      linarith
    change
      (certificate.outputPoint.s1 : ℝ) ^ 2 +
          (certificate.outputPoint.s2 : ℝ) ^ 2 +
          (certificate.outputPoint.s3 : ℝ) ^ 2 ≤
        (certificate.outputPoint.s0 : ℝ) ^ 2
    norm_cast

/-- Rational reconstruction commutes with exact embedding into the reals. -/
theorem idealReconstruct_toReal (measurement : RationalMeasurement) :
    (idealReconstruct measurement).toReal =
      IdealLinear.reconstruct (measurementToReal measurement) := by
  ext <;> simp [idealReconstruct, RationalStokes.toReal, measurementToReal,
    IdealLinear.reconstruct]

/-- A valid certificate's point output is the existing exact-real closed-form
reconstruction of its point measurement. -/
theorem Valid.outputMatchesExactReal {certificate : ReconstructionCertificate}
    (valid : certificate.Valid) :
    certificate.outputPoint.toReal =
      IdealLinear.reconstruct (measurementToReal certificate.inputPoint) := by
  rw [valid.outputMatchesReconstruction]
  exact idealReconstruct_toReal certificate.inputPoint

/-- The rational residual upper bound remains true after exact casting to reals. -/
theorem Valid.residualBoundExactReal {certificate : ReconstructionCertificate}
    (valid : certificate.Valid) :
    (residualLInf certificate.inputPoint : ℝ) ≤
      (certificate.measurementResidualUpper : ℝ) := by
  exact (Rat.cast_le (K := ℝ)).2 valid.measurementResidualBound

/-- The rational reconstruction-error upper bound remains true after exact
casting to reals. -/
theorem Valid.reconstructionErrorBoundExactReal
    {certificate : ReconstructionCertificate} (valid : certificate.Valid) :
    (l1Error certificate.outputPoint certificate.truth : ℝ) ≤
      (certificate.reconstructionErrorUpper : ℝ) := by
  exact (Rat.cast_le (K := ℝ)).2 valid.reconstructionErrorBound

end ReconstructionCertificate

end Verification

end LeanPolar
