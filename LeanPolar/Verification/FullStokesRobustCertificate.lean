module

public import LeanPolar.Verification.RobustCertificate
public import LeanPolar.Reconstruction.FullStokesRobustSpecification
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-rational robust certificates for six-state full-Stokes reconstruction

This certificate is separate from the four-linear-analyzer certificate.  Its
fixed model has six `H,V,D,A,R,L` channels and four modulation coefficients,
so no `S₃ = 0` premise appears in the checked specification.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Source identity for the six-state exact-real model and its error bounds. -/
def expectedFullStokesRobustSourceHash : String :=
  "481823b9794f1c7b526ad64d1e92dc8cd174e0b1c1ef45f64d5dbc72b0a2dcb6"

/-- Identity of the fixed rational `H,V,D,A,R,L` matrix convention. -/
def expectedFullStokesModelHash : String :=
  "8d8fe7d901cadef93d9a40f94df0afd0eb52ab064244df59da50f42991c9baee"

abbrev RationalFullStokesMeasurement := Fin 6 → ℚ
abbrev RationalFullStokesCalibration := Matrix (Fin 6) (Fin 4) ℚ

namespace RationalStokes

/-- All four coordinate magnitudes used by full-Stokes coefficient bounds. -/
def fullL1 (s : RationalStokes) : ℚ :=
  |s.s0| + |s.s1| + |s.s2| + |s.s3|

def fullCoordinates (s : RationalStokes) : Fin 4 → ℚ :=
  ![s.s0, s.s1, s.s2, s.s3]

end RationalStokes

/-- Exact rational six-state modulation matrix in `H,V,D,A,R,L` order. -/
def fullStokesIdealModulation : RationalFullStokesCalibration := !![
  (1 / 2 : ℚ),  (1 / 2 : ℚ),  0,              0;
  (1 / 2 : ℚ), -(1 / 2 : ℚ),  0,              0;
  (1 / 2 : ℚ),  0,              (1 / 2 : ℚ),  0;
  (1 / 2 : ℚ),  0,             -(1 / 2 : ℚ),  0;
  (1 / 2 : ℚ),  0,              0,              (1 / 2 : ℚ);
  (1 / 2 : ℚ),  0,              0,             -(1 / 2 : ℚ)
]

def fullStokesIdealMeasure (s : RationalStokes) : RationalFullStokesMeasurement :=
  Matrix.mulVec fullStokesIdealModulation s.fullCoordinates

def fullStokesIdealReconstruct
    (measurement : RationalFullStokesMeasurement) : RationalStokes :=
  ⟨measurement 0 + measurement 1,
    measurement 0 - measurement 1,
    measurement 2 - measurement 3,
    measurement 4 - measurement 5⟩

/-- Version-1 proof-carrying object for the six-state full-Stokes model. -/
structure FullStokesRobustReconstructionCertificate where
  sourceHash : String
  modelHash : String
  inputMeasurement : Fin 6 → RationalInterval
  calibration : Matrix (Fin 6) (Fin 4) RationalInterval
  noise : Fin 6 → RationalInterval
  truth : RationalStokes
  output : Fin 4 → RationalInterval
  calibrationRadius : ℚ
  noiseRadius : ℚ
  physicalityMarginLower : ℚ
  measurementEnclosureUpper : ℚ
  reconstructionLInfUpper : ℚ
  reconstructionL1Upper : ℚ
  arithmeticSemantics : ArithmeticSemantics
  producerVersion : String

namespace FullStokesRobustReconstructionCertificate

def forwardRadius (certificate : FullStokesRobustReconstructionCertificate) : ℚ :=
  certificate.calibrationRadius * certificate.truth.fullL1 +
    certificate.noiseRadius

def coordinateError (certificate : FullStokesRobustReconstructionCertificate) : ℚ :=
  2 * certificate.forwardRadius

def expectedInput (certificate : FullStokesRobustReconstructionCertificate)
    (channel : Fin 6) : RationalInterval :=
  .centered (fullStokesIdealMeasure certificate.truth channel)
    certificate.forwardRadius

def expectedCalibration (certificate : FullStokesRobustReconstructionCertificate)
    (channel : Fin 6) (coefficient : Fin 4) : RationalInterval :=
  .centered (fullStokesIdealModulation channel coefficient)
    certificate.calibrationRadius

def expectedNoise (certificate : FullStokesRobustReconstructionCertificate)
    (_channel : Fin 6) : RationalInterval :=
  .centered 0 certificate.noiseRadius

def expectedOutput (certificate : FullStokesRobustReconstructionCertificate)
    (coordinate : Fin 4) : RationalInterval :=
  ![.centered certificate.truth.s0 certificate.coordinateError,
    .centered certificate.truth.s1 certificate.coordinateError,
    .centered certificate.truth.s2 certificate.coordinateError,
    .centered certificate.truth.s3 certificate.coordinateError] coordinate

def outputPhysicalityMargin
    (certificate : FullStokesRobustReconstructionCertificate) : ℚ :=
  (certificate.output 0).lower ^ 2 -
    (certificate.output 1).absUpper ^ 2 -
    (certificate.output 2).absUpper ^ 2 -
    (certificate.output 3).absUpper ^ 2

def MetadataValid (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  certificate.sourceHash = expectedFullStokesRobustSourceHash ∧
    certificate.modelHash = expectedFullStokesModelHash ∧
    certificate.arithmeticSemantics = .exactRational ∧
    certificate.producerVersion ≠ ""

def BoxesOrdered (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  (∀ channel, (certificate.inputMeasurement channel).Ordered) ∧
    (∀ channel coefficient, (certificate.calibration channel coefficient).Ordered) ∧
    (∀ channel, (certificate.noise channel).Ordered) ∧
    (∀ coordinate, (certificate.output coordinate).Ordered)

/-- The checker recomputes every declared box and rejects point-only replay. -/
def ModelMatches (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  0 ≤ certificate.calibrationRadius ∧
    0 ≤ certificate.noiseRadius ∧
    (0 < certificate.calibrationRadius ∨ 0 < certificate.noiseRadius) ∧
    (∀ channel coefficient,
      certificate.calibration channel coefficient =
        certificate.expectedCalibration channel coefficient) ∧
    (∀ channel, certificate.noise channel = certificate.expectedNoise channel) ∧
    (∀ channel,
      certificate.inputMeasurement channel = certificate.expectedInput channel) ∧
    (∀ coordinate, certificate.output coordinate = certificate.expectedOutput coordinate)

def ClaimsSound (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  0 ≤ (certificate.output 0).lower ∧
    0 ≤ certificate.physicalityMarginLower ∧
    certificate.physicalityMarginLower ≤ certificate.outputPhysicalityMargin ∧
    0 ≤ certificate.measurementEnclosureUpper ∧
    certificate.forwardRadius ≤ certificate.measurementEnclosureUpper ∧
    0 ≤ certificate.reconstructionLInfUpper ∧
    certificate.coordinateError ≤ certificate.reconstructionLInfUpper ∧
    0 ≤ certificate.reconstructionL1Upper ∧
    8 * certificate.forwardRadius ≤ certificate.reconstructionL1Upper

/-- The measurement and raw-inverse part of certificate validity, without the
whole-output-box physicality claim.  This is the reusable premise for checked
postprocessors that make the final estimate physical by construction or by a
separate cone-aligned enclosure. -/
def ForwardClaimsSound
    (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  0 ≤ certificate.measurementEnclosureUpper ∧
    certificate.forwardRadius ≤ certificate.measurementEnclosureUpper ∧
    0 ≤ certificate.reconstructionLInfUpper ∧
    certificate.coordinateError ≤ certificate.reconstructionLInfUpper ∧
    0 ≤ certificate.reconstructionL1Upper ∧
    8 * certificate.forwardRadius ≤ certificate.reconstructionL1Upper

/-- Exact forward-model and raw-reconstruction validity.  Unlike `Valid`, this
predicate does not claim that every raw inverse inside the independent output
box is physical. -/
def ForwardValid
    (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  certificate.MetadataValid ∧ certificate.BoxesOrdered ∧
    certificate.ModelMatches ∧ certificate.ForwardClaimsSound

instance (certificate : FullStokesRobustReconstructionCertificate) :
    Decidable certificate.ForwardValid := by
  unfold ForwardValid MetadataValid BoxesOrdered ModelMatches ForwardClaimsSound
  infer_instance

def Valid (certificate : FullStokesRobustReconstructionCertificate) : Prop :=
  certificate.MetadataValid ∧ certificate.BoxesOrdered ∧
    certificate.ModelMatches ∧ certificate.ClaimsSound

instance (certificate : FullStokesRobustReconstructionCertificate) :
    Decidable certificate.Valid := by
  unfold Valid MetadataValid BoxesOrdered ModelMatches ClaimsSound
  infer_instance

/-- A certificate accepted by the original whole-box checker also supplies the
weaker forward-model validity needed by cone-aligned postprocessors. -/
theorem Valid.forwardValid
    {certificate : FullStokesRobustReconstructionCertificate}
    (valid : certificate.Valid) : certificate.ForwardValid := by
  rcases valid with ⟨hMetadata, hBoxes, hModel, hClaims⟩
  rcases hClaims with
    ⟨_hIntensity, _hMarginNonnegative, _hMargin,
      hMeasurementNonnegative, hMeasurementBound,
      hLInfNonnegative, hLInfBound, hL1Nonnegative, hL1Bound⟩
  exact ⟨hMetadata, hBoxes, hModel,
    hMeasurementNonnegative, hMeasurementBound,
    hLInfNonnegative, hLInfBound, hL1Nonnegative, hL1Bound⟩

/-- Every exact-real Stokes vector inside an accepted output box is physical.
This is a conservative whole-box statement; boundary states can fail it for
every symmetric positive radius even though `S₃` is observable. -/
theorem Valid.outputBoxPhysicalReal
    {certificate : FullStokesRobustReconstructionCertificate}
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
  have hS0Lower : (certificate.output 0).lower ≤ estimate.s0 := hEstimate.1.1
  have hIntensityLowerReal : (0 : ℝ) ≤ (certificate.output 0).lower := by
    exact_mod_cast hIntensityLower
  have hS0Nonnegative : 0 ≤ estimate.s0 := hIntensityLowerReal.trans hS0Lower
  have hS1Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.1
  have hS2Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.1
  have hS3Abs := RationalInterval.abs_le_absUpper_real hEstimate.2.2.2
  have hS0Squares :
      ((certificate.output 0).lower : ℝ) ^ 2 ≤ estimate.s0 ^ 2 := by
    have hProduct :
        0 ≤ (estimate.s0 - (certificate.output 0).lower) *
          (estimate.s0 + (certificate.output 0).lower) := by
      exact mul_nonneg (sub_nonneg.mpr hS0Lower) (by linarith)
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

end FullStokesRobustReconstructionCertificate

end Verification

end LeanPolar
