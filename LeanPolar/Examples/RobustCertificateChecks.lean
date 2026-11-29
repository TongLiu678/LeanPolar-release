module

public import LeanPolar.Verification.RobustChecker
public meta import LeanPolar.Verification.RobustChecker

@[expose] public section

namespace LeanPolar

open Verification

/-- A non-point certificate for the interior state `(1, 0.3, 0.4, 0)` with
uniform coefficient radius `0.01` and channel-noise radius `0.005`. -/
def interiorRobustCertificate : RobustReconstructionCertificate := {
  sourceHash := expectedRobustSourceHash
  modelHash := expectedModelHash
  inputMeasurement := ![
    { lower := 157 / 250, upper := 84 / 125 },
    { lower := 339 / 500, upper := 361 / 500 },
    { lower := 41 / 125, upper := 93 / 250 },
    { lower := 139 / 500, upper := 161 / 500 }
  ]
  calibration := !![
    { lower := 49 / 100, upper := 51 / 100 },
      { lower := 49 / 100, upper := 51 / 100 },
      { lower := -1 / 100, upper := 1 / 100 };
    { lower := 49 / 100, upper := 51 / 100 },
      { lower := -1 / 100, upper := 1 / 100 },
      { lower := 49 / 100, upper := 51 / 100 };
    { lower := 49 / 100, upper := 51 / 100 },
      { lower := -51 / 100, upper := -49 / 100 },
      { lower := -1 / 100, upper := 1 / 100 };
    { lower := 49 / 100, upper := 51 / 100 },
      { lower := -1 / 100, upper := 1 / 100 },
      { lower := -51 / 100, upper := -49 / 100 }
  ]
  noise := ![
    { lower := -1 / 200, upper := 1 / 200 },
    { lower := -1 / 200, upper := 1 / 200 },
    { lower := -1 / 200, upper := 1 / 200 },
    { lower := -1 / 200, upper := 1 / 200 }
  ]
  truth := { s0 := 1, s1 := 3 / 10, s2 := 2 / 5, s3 := 0 }
  output := ![
    { lower := 239 / 250, upper := 261 / 250 },
    { lower := 32 / 125, upper := 43 / 125 },
    { lower := 89 / 250, upper := 111 / 250 },
    .point 0
  ]
  calibrationRadius := 1 / 100
  noiseRadius := 1 / 200
  physicalityMarginLower := 9351 / 15625
  measurementResidualUpper := 11 / 250
  reconstructionLInfUpper := 11 / 250
  reconstructionL1Upper := 33 / 250
  arithmeticSemantics := .exactRational
  producerVersion := "hand-authored-robust/2"
}

example : RobustCertificateChecker.check interiorRobustCertificate = true := by
  native_decide

def tamperedCalibrationCertificate : RobustReconstructionCertificate := {
  interiorRobustCertificate with
  calibration := fun channel coefficient =>
    if channel = 0 ∧ coefficient = 0 then
      { lower := 49 / 100, upper := 13 / 25 }
    else interiorRobustCertificate.calibration channel coefficient
}

def underclaimedErrorCertificate : RobustReconstructionCertificate := {
  interiorRobustCertificate with reconstructionLInfUpper := 1 / 100
}

def zeroRadiusRobustCertificate : RobustReconstructionCertificate := {
  interiorRobustCertificate with
  calibrationRadius := 0
  noiseRadius := 0
}

example : RobustCertificateChecker.check tamperedCalibrationCertificate = false := by
  native_decide

example : RobustCertificateChecker.check underclaimedErrorCertificate = false := by
  native_decide

example : RobustCertificateChecker.check zeroRadiusRobustCertificate = false := by
  native_decide

end LeanPolar
