module

public import LeanPolar.Verification.Checker
public meta import LeanPolar.Verification.Checker

@[expose] public section

namespace LeanPolar

open Verification

/-- A hand-authored exact-rational certificate for horizontal polarization. -/
def horizontalCertificate : ReconstructionCertificate := {
  sourceHash := expectedSourceHash
  modelHash := expectedModelHash
  inputMeasurement :=
    ![.point 1, .point (1 / 2), .point 0, .point (1 / 2)]
  calibration := !![
    .point (1 / 2),  .point (1 / 2),  .point 0;
    .point (1 / 2),  .point 0,        .point (1 / 2);
    .point (1 / 2),  .point (-1 / 2), .point 0;
    .point (1 / 2),  .point 0,        .point (-1 / 2)
  ]
  noise := ![.point 0, .point 0, .point 0, .point 0]
  truth := { s0 := 1, s1 := 1, s2 := 0, s3 := 0 }
  output := ![.point 1, .point 1, .point 0, .point 0]
  physicalityMarginLower := 0
  measurementResidualUpper := 0
  reconstructionErrorUpper := 0
  arithmeticSemantics := .exactRational
  producerVersion := "hand-authored/1"
}

example : CertificateChecker.check horizontalCertificate = true := by native_decide

/-- A successful Boolean check yields the exact certificate specification. -/
example (certificate : ReconstructionCertificate)
    (hCheck : CertificateChecker.check certificate = true) :
    certificate.Valid :=
  CertificateChecker.check_sound hCheck

/-- The rational certificate entails a physical Stokes vector over exact reals. -/
example : horizontalCertificate.outputPoint.toReal.Physical :=
  CertificateChecker.check_physical (by native_decide)

def swappedChannelsCertificate : ReconstructionCertificate := {
  horizontalCertificate with
  inputMeasurement :=
    ![.point 0, .point (1 / 2), .point 1, .point (1 / 2)]
}

def wrongS3Certificate : ReconstructionCertificate := {
  horizontalCertificate with
  output := ![.point 1, .point 1, .point 0, .point 1]
}

def invalidIntervalCertificate : ReconstructionCertificate := {
  horizontalCertificate with
  inputMeasurement :=
    ![{ lower := 1, upper := 0 }, .point (1 / 2), .point 0, .point (1 / 2)]
}

def negativeMarginCertificate : ReconstructionCertificate := {
  horizontalCertificate with physicalityMarginLower := -1
}

def staleHashCertificate : ReconstructionCertificate := {
  horizontalCertificate with sourceHash := "stale-source-hash"
}

example : CertificateChecker.check swappedChannelsCertificate = false := by native_decide
example : CertificateChecker.check wrongS3Certificate = false := by native_decide
example : CertificateChecker.check invalidIntervalCertificate = false := by native_decide
example : CertificateChecker.check negativeMarginCertificate = false := by native_decide
example : CertificateChecker.check staleHashCertificate = false := by native_decide

end LeanPolar
