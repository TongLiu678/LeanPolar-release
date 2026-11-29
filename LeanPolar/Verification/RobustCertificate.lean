module

public import LeanPolar.Verification.Certificate
public import LeanPolar.Reconstruction.RobustSpecification
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-rational robust reconstruction certificates

Version 2 certifies a genuinely non-point uncertainty region for the fixed
four-analyzer inverse.  All twelve modulation coefficients share one declared
radius and all four additive-noise channels share one declared radius.  The
checker recomputes every interval and analytic bound from those radii; the
untrusted producer cannot supply unrelated boxes.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Source identity for the exact-real measurement, inverse, and robustness
theorems reused by version 2.  Schema separation is supplied by the distinct
certificate type and checker. -/
def expectedRobustSourceHash : String :=
  expectedSourceHash

namespace RationalInterval

/-- Closed interval with an exact rational center and radius. -/
def centered (center radius : ℚ) : RationalInterval :=
  ⟨center - radius, center + radius⟩

/-- Rational membership in a closed interval. -/
def Contains (interval : RationalInterval) (value : ℚ) : Prop :=
  interval.lower ≤ value ∧ value ≤ interval.upper

/-- Exact-real membership in the rational enclosure. -/
def ContainsReal (interval : RationalInterval) (value : ℝ) : Prop :=
  (interval.lower : ℝ) ≤ value ∧ value ≤ (interval.upper : ℝ)

instance (interval : RationalInterval) (value : ℚ) :
    Decidable (interval.Contains value) := by
  unfold Contains
  infer_instance

/-- Largest endpoint magnitude. -/
def absUpper (interval : RationalInterval) : ℚ :=
  max |interval.lower| |interval.upper|

theorem abs_le_absUpper {interval : RationalInterval} {value : ℚ}
    (hValue : interval.Contains value) :
    |value| ≤ interval.absUpper := by
  have hLower : |interval.lower| ≤ interval.absUpper := le_max_left _ _
  have hUpper : |interval.upper| ≤ interval.absUpper := le_max_right _ _
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg hLower) <|
      le_trans (neg_abs_le interval.lower) hValue.1
  · exact le_trans hValue.2 <| le_trans (le_abs_self interval.upper) hUpper

theorem absUpper_nonnegative (interval : RationalInterval) :
    0 ≤ interval.absUpper :=
  le_trans (abs_nonneg interval.lower) (le_max_left _ _)

theorem abs_le_absUpper_real {interval : RationalInterval} {value : ℝ}
    (hValue : interval.ContainsReal value) :
    |value| ≤ (interval.absUpper : ℝ) := by
  have hLower : |(interval.lower : ℝ)| ≤ (interval.absUpper : ℝ) := by
    norm_cast
    exact le_max_left _ _
  have hUpper : |(interval.upper : ℝ)| ≤ (interval.absUpper : ℝ) := by
    norm_cast
    exact le_max_right _ _
  rw [abs_le]
  constructor
  · exact le_trans (neg_le_neg hLower) <|
      le_trans (neg_abs_le (interval.lower : ℝ)) hValue.1
  · exact le_trans hValue.2 <|
      le_trans (le_abs_self (interval.upper : ℝ)) hUpper

end RationalInterval

namespace RationalStokes

/-- Four-coordinate membership in a rational output box. -/
def InBox (s : RationalStokes) (box : Fin 4 → RationalInterval) : Prop :=
  (box 0).Contains s.s0 ∧ (box 1).Contains s.s1 ∧
    (box 2).Contains s.s2 ∧ (box 3).Contains s.s3

/-- Observable-coordinate `L1` magnitude used by the coefficient perturbation
bound. -/
def observableL1 (s : RationalStokes) : ℚ :=
  |s.s0| + |s.s1| + |s.s2|

end RationalStokes

/-- Exact-real Stokes membership in a rational certificate box. -/
def RealStokesInBox (s : Stokes) (box : Fin 4 → RationalInterval) : Prop :=
  (box 0).ContainsReal s.s0 ∧ (box 1).ContainsReal s.s1 ∧
    (box 2).ContainsReal s.s2 ∧ (box 3).ContainsReal s.s3

/-- Version-2 proof-carrying object.  Its calibration and noise boxes must be
the exact centered boxes implied by `calibrationRadius` and `noiseRadius`. -/
structure RobustReconstructionCertificate where
  sourceHash : String
  modelHash : String
  inputMeasurement : Fin 4 → RationalInterval
  calibration : Matrix (Fin 4) (Fin 3) RationalInterval
  noise : Fin 4 → RationalInterval
  truth : RationalStokes
  output : Fin 4 → RationalInterval
  calibrationRadius : ℚ
  noiseRadius : ℚ
  physicalityMarginLower : ℚ
  measurementResidualUpper : ℚ
  reconstructionLInfUpper : ℚ
  reconstructionL1Upper : ℚ
  arithmeticSemantics : ArithmeticSemantics
  producerVersion : String

namespace RobustReconstructionCertificate

/-- Uniform per-channel forward radius derived from all coefficient and noise
intervals. -/
def forwardRadius (certificate : RobustReconstructionCertificate) : ℚ :=
  certificate.calibrationRadius * certificate.truth.observableL1 +
    certificate.noiseRadius

/-- Uniform coordinate error of the fixed inverse. -/
def coordinateError (certificate : RobustReconstructionCertificate) : ℚ :=
  2 * certificate.forwardRadius

def expectedInput (certificate : RobustReconstructionCertificate)
    (channel : Fin 4) : RationalInterval :=
  .centered (idealMeasure certificate.truth channel) certificate.forwardRadius

def expectedCalibration (certificate : RobustReconstructionCertificate)
    (channel : Fin 4) (coefficient : Fin 3) : RationalInterval :=
  .centered (idealModulation channel coefficient) certificate.calibrationRadius

def expectedNoise (certificate : RobustReconstructionCertificate)
    (_channel : Fin 4) : RationalInterval :=
  .centered 0 certificate.noiseRadius

def expectedOutput (certificate : RobustReconstructionCertificate)
    (coordinate : Fin 4) : RationalInterval :=
  ![.centered certificate.truth.s0 certificate.coordinateError,
    .centered certificate.truth.s1 certificate.coordinateError,
    .centered certificate.truth.s2 certificate.coordinateError,
    .point 0] coordinate

/-- A sufficient lower bound for the Stokes-cone margin over the whole output
box.  The checker separately requires the intensity lower endpoint to be
nonnegative. -/
def outputPhysicalityMargin (certificate : RobustReconstructionCertificate) : ℚ :=
  (certificate.output 0).lower ^ 2 -
    (certificate.output 1).absUpper ^ 2 -
    (certificate.output 2).absUpper ^ 2 -
    (certificate.output 3).absUpper ^ 2

def MetadataValid (certificate : RobustReconstructionCertificate) : Prop :=
  certificate.sourceHash = expectedRobustSourceHash ∧
    certificate.modelHash = expectedModelHash ∧
    certificate.arithmeticSemantics = .exactRational ∧
    certificate.producerVersion ≠ ""

def BoxesOrdered (certificate : RobustReconstructionCertificate) : Prop :=
  (∀ channel, (certificate.inputMeasurement channel).Ordered) ∧
    (∀ channel coefficient, (certificate.calibration channel coefficient).Ordered) ∧
    (∀ channel, (certificate.noise channel).Ordered) ∧
    (∀ coordinate, (certificate.output coordinate).Ordered)

/-- Structural link from the declared uncertainty radii to all certificate
boxes and the fixed inverse.  Positive uncertainty excludes replaying the
version-1 point case as a purported robust result. -/
def ModelMatches (certificate : RobustReconstructionCertificate) : Prop :=
  0 ≤ certificate.calibrationRadius ∧
    0 ≤ certificate.noiseRadius ∧
    (0 < certificate.calibrationRadius ∨ 0 < certificate.noiseRadius) ∧
    certificate.truth.s3 = 0 ∧
    (∀ channel coefficient,
      certificate.calibration channel coefficient =
        certificate.expectedCalibration channel coefficient) ∧
    (∀ channel, certificate.noise channel = certificate.expectedNoise channel) ∧
    (∀ channel,
      certificate.inputMeasurement channel = certificate.expectedInput channel) ∧
    (∀ coordinate, certificate.output coordinate = certificate.expectedOutput coordinate)

/-- Checked claims.  Lower bounds may be conservative, but none may be lower
than the analytic value recomputed by the checker. -/
def ClaimsSound (certificate : RobustReconstructionCertificate) : Prop :=
  0 ≤ (certificate.output 0).lower ∧
    0 ≤ certificate.physicalityMarginLower ∧
    certificate.physicalityMarginLower ≤ certificate.outputPhysicalityMargin ∧
    0 ≤ certificate.measurementResidualUpper ∧
    2 * certificate.forwardRadius ≤ certificate.measurementResidualUpper ∧
    0 ≤ certificate.reconstructionLInfUpper ∧
    certificate.coordinateError ≤ certificate.reconstructionLInfUpper ∧
    0 ≤ certificate.reconstructionL1Upper ∧
    6 * certificate.forwardRadius ≤ certificate.reconstructionL1Upper

/-- Exact proposition decided by the robust Boolean checker. -/
def Valid (certificate : RobustReconstructionCertificate) : Prop :=
  certificate.MetadataValid ∧ certificate.BoxesOrdered ∧
    certificate.ModelMatches ∧ certificate.ClaimsSound

instance (certificate : RobustReconstructionCertificate) :
    Decidable certificate.Valid := by
  unfold Valid MetadataValid BoxesOrdered ModelMatches ClaimsSound
  infer_instance

/-- Any rational Stokes vector in a valid certificate's output box is physical
after exact embedding into the reals. -/
theorem Valid.outputBoxPhysical {certificate : RobustReconstructionCertificate}
    (valid : certificate.Valid) {estimate : RationalStokes}
    (hEstimate : estimate.InBox certificate.output) :
    estimate.toReal.Physical := by
  rcases valid with ⟨_, hOrdered, _, hClaims⟩
  rcases hOrdered with ⟨_, _, _, hOutputOrdered⟩
  rcases hClaims with
    ⟨hIntensityLower, hClaimedMargin, hMarginBound, _, _, _, _, _, _⟩
  have hBoxMargin : 0 ≤ certificate.outputPhysicalityMargin :=
    hClaimedMargin.trans hMarginBound
  have hS0Lower : (certificate.output 0).lower ≤ estimate.s0 := hEstimate.1.1
  have hS0Nonnegative : 0 ≤ estimate.s0 := hIntensityLower.trans hS0Lower
  have hS1Abs := RationalInterval.abs_le_absUpper hEstimate.2.1
  have hS2Abs := RationalInterval.abs_le_absUpper hEstimate.2.2.1
  have hS3Abs := RationalInterval.abs_le_absUpper hEstimate.2.2.2
  have hS0Squares :
      (certificate.output 0).lower ^ 2 ≤ estimate.s0 ^ 2 := by
    have hProduct :
        0 ≤ (estimate.s0 - (certificate.output 0).lower) *
          (estimate.s0 + (certificate.output 0).lower) := by
      exact mul_nonneg (sub_nonneg.mpr hS0Lower) (by linarith)
    nlinarith
  have hS1Squares :
      estimate.s1 ^ 2 ≤ (certificate.output 1).absUpper ^ 2 := by
    have hAbs := abs_le.mp hS1Abs
    have hProduct :
        0 ≤ ((certificate.output 1).absUpper - estimate.s1) *
          ((certificate.output 1).absUpper + estimate.s1) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  have hS2Squares :
      estimate.s2 ^ 2 ≤ (certificate.output 2).absUpper ^ 2 := by
    have hAbs := abs_le.mp hS2Abs
    have hProduct :
        0 ≤ ((certificate.output 2).absUpper - estimate.s2) *
          ((certificate.output 2).absUpper + estimate.s2) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  have hS3Squares :
      estimate.s3 ^ 2 ≤ (certificate.output 3).absUpper ^ 2 := by
    have hAbs := abs_le.mp hS3Abs
    have hProduct :
        0 ≤ ((certificate.output 3).absUpper - estimate.s3) *
          ((certificate.output 3).absUpper + estimate.s3) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  constructor
  · exact (Rat.cast_nonneg (K := ℝ)).2 hS0Nonnegative
  · have hCone :
        estimate.s1 ^ 2 + estimate.s2 ^ 2 + estimate.s3 ^ 2 ≤
          estimate.s0 ^ 2 := by
      dsimp [outputPhysicalityMargin] at hBoxMargin
      nlinarith
    change
      (estimate.s1 : ℝ) ^ 2 + (estimate.s2 : ℝ) ^ 2 + (estimate.s3 : ℝ) ^ 2 ≤
        (estimate.s0 : ℝ) ^ 2
    norm_cast

/-- The same whole-box physicality result for arbitrary exact-real values, not
only rational sample points. -/
theorem Valid.outputBoxPhysicalReal {certificate : RobustReconstructionCertificate}
    (valid : certificate.Valid) {estimate : Stokes}
    (hEstimate : RealStokesInBox estimate certificate.output) :
    estimate.Physical := by
  rcases valid with ⟨_, _, _, hClaims⟩
  rcases hClaims with
    ⟨hIntensityLower, hClaimedMargin, hMarginBound, _, _, _, _, _, _⟩
  have hBoxMarginRat : 0 ≤ certificate.outputPhysicalityMargin :=
    hClaimedMargin.trans hMarginBound
  have hBoxMargin :
      0 ≤ ((certificate.output 0).lower : ℝ) ^ 2 -
        ((certificate.output 1).absUpper : ℝ) ^ 2 -
        ((certificate.output 2).absUpper : ℝ) ^ 2 -
        ((certificate.output 3).absUpper : ℝ) ^ 2 := by
    exact_mod_cast hBoxMarginRat
  have hS0LowerReal : (certificate.output 0).lower ≤ estimate.s0 := hEstimate.1.1
  have hIntensityLowerReal : (0 : ℝ) ≤ (certificate.output 0).lower := by
    exact_mod_cast hIntensityLower
  have hS0Nonnegative : 0 ≤ estimate.s0 :=
    hIntensityLowerReal.trans hS0LowerReal
  have hS1Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.1
  have hS2Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.1
  have hS3Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.2
  have hS0Squares :
      ((certificate.output 0).lower : ℝ) ^ 2 ≤ estimate.s0 ^ 2 := by
    have hProduct :
        0 ≤ (estimate.s0 - (certificate.output 0).lower) *
          (estimate.s0 + (certificate.output 0).lower) := by
      exact mul_nonneg (sub_nonneg.mpr hS0LowerReal) (by linarith)
    nlinarith
  have hS1Squares :
      estimate.s1 ^ 2 ≤ ((certificate.output 1).absUpper : ℝ) ^ 2 := by
    have hAbs := abs_le.mp hS1Abs
    have hProduct :
        0 ≤ ((certificate.output 1).absUpper - estimate.s1) *
          ((certificate.output 1).absUpper + estimate.s1) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  have hS2Squares :
      estimate.s2 ^ 2 ≤ ((certificate.output 2).absUpper : ℝ) ^ 2 := by
    have hAbs := abs_le.mp hS2Abs
    have hProduct :
        0 ≤ ((certificate.output 2).absUpper - estimate.s2) *
          ((certificate.output 2).absUpper + estimate.s2) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  have hS3Squares :
      estimate.s3 ^ 2 ≤ ((certificate.output 3).absUpper : ℝ) ^ 2 := by
    have hAbs := abs_le.mp hS3Abs
    have hProduct :
        0 ≤ ((certificate.output 3).absUpper - estimate.s3) *
          ((certificate.output 3).absUpper + estimate.s3) := by
      exact mul_nonneg (sub_nonneg.mpr hAbs.2) (by linarith)
    nlinarith
  constructor
  · exact hS0Nonnegative
  · nlinarith

end RobustReconstructionCertificate

end Verification

end LeanPolar
