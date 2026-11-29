module

public import LeanPolar.Verification.FullStokesRobustChecker
public meta import LeanPolar.Verification.FullStokesRobustChecker

@[expose] public section

namespace LeanPolar

open Verification

def circularInteriorTruth : RationalStokes :=
  { s0 := 1, s1 := 1 / 10, s2 := -(1 / 10), s3 := 1 / 4 }

def circularCalibrationRadius : ℚ := 1 / 10000
def circularNoiseRadius : ℚ := 1 / 10000
def circularForwardRadius : ℚ := 49 / 200000
def circularCoordinateError : ℚ := 49 / 100000

/-- A non-point certificate whose truth has a nonzero circular coordinate. -/
def circularInteriorRobustCertificate :
    FullStokesRobustReconstructionCertificate := {
  sourceHash := expectedFullStokesRobustSourceHash
  modelHash := expectedFullStokesModelHash
  inputMeasurement := fun channel =>
    .centered (fullStokesIdealMeasure circularInteriorTruth channel)
      circularForwardRadius
  calibration := fun channel coefficient =>
    .centered (fullStokesIdealModulation channel coefficient)
      circularCalibrationRadius
  noise := fun _channel => .centered 0 circularNoiseRadius
  truth := circularInteriorTruth
  output := ![
    .centered 1 circularCoordinateError,
    .centered (1 / 10) circularCoordinateError,
    .centered (-(1 / 10)) circularCoordinateError,
    .centered (1 / 4) circularCoordinateError
  ]
  calibrationRadius := circularCalibrationRadius
  noiseRadius := circularNoiseRadius
  physicalityMarginLower := 0
  measurementEnclosureUpper := circularForwardRadius
  reconstructionLInfUpper := circularCoordinateError
  reconstructionL1Upper := 49 / 25000
  arithmeticSemantics := .exactRational
  producerVersion := "hand-authored-full-stokes/1"
}

example : FullStokesRobustCertificateChecker.check
    circularInteriorRobustCertificate = true := by
  native_decide

def circularZeroRadiusCertificate : FullStokesRobustReconstructionCertificate := {
  circularInteriorRobustCertificate with
  calibrationRadius := 0
  noiseRadius := 0
}

def circularTamperedOutputCertificate :
    FullStokesRobustReconstructionCertificate := {
  circularInteriorRobustCertificate with
  output := fun coordinate =>
    if coordinate = 3 then .point 0
    else circularInteriorRobustCertificate.output coordinate
}

example : FullStokesRobustCertificateChecker.check
    circularZeroRadiusCertificate = false := by
  native_decide

example : FullStokesRobustCertificateChecker.check
    circularTamperedOutputCertificate = false := by
  native_decide

def rightCircularBoundaryTruth : RationalStokes :=
  { s0 := 1, s1 := 0, s2 := 0, s3 := 1 }

/-- All model boxes and analytic error bounds match, but the symmetric
axis-aligned output box around a pure circular boundary state crosses outside
the Stokes cone.  The conservative whole-box checker therefore rejects it. -/
def rightCircularBoundaryRobustCertificate :
    FullStokesRobustReconstructionCertificate := {
  sourceHash := expectedFullStokesRobustSourceHash
  modelHash := expectedFullStokesModelHash
  inputMeasurement := fun channel =>
    .centered (fullStokesIdealMeasure rightCircularBoundaryTruth channel)
      (1 / 1000000)
  calibration := fun channel coefficient =>
    .point (fullStokesIdealModulation channel coefficient)
  noise := fun _channel => .centered 0 (1 / 1000000)
  truth := rightCircularBoundaryTruth
  output := ![
    .centered 1 (1 / 500000),
    .centered 0 (1 / 500000),
    .centered 0 (1 / 500000),
    .centered 1 (1 / 500000)
  ]
  calibrationRadius := 0
  noiseRadius := 1 / 1000000
  physicalityMarginLower := 0
  measurementEnclosureUpper := 1 / 1000000
  reconstructionLInfUpper := 1 / 500000
  reconstructionL1Upper := 1 / 125000
  arithmeticSemantics := .exactRational
  producerVersion := "hand-authored-full-stokes-boundary/1"
}

example : FullStokesRobustCertificateChecker.check
    rightCircularBoundaryRobustCertificate = false := by
  native_decide

end LeanPolar
