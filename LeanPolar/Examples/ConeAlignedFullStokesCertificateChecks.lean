module

public import LeanPolar.Examples.FullStokesRobustCertificateChecks
public import LeanPolar.Verification.ConeAlignedFullStokesSoundness
public meta import LeanPolar.Examples.FullStokesRobustCertificateChecks
public meta import LeanPolar.Verification.ConeAlignedFullStokesChecker

/-!
# Executable checks for the cone-aligned full-Stokes certificate

The underlying nonzero-radius pure circular raw certificate remains rejected by
the original whole-box checker.  A 99.9992% polarized-coordinate contraction
makes the recomputed output enclosure strictly physical while retaining an
explicit error bound against the original circular truth.
-/

@[expose] public section

namespace LeanPolar

open Verification

def rightCircularRetention : ℚ := 124999 / 125000

/-- The raw forward model and inverse bounds are sound even though its
independent output box is not wholly physical. -/
example : rightCircularBoundaryRobustCertificate.ForwardValid := by
  native_decide

/-- A nonzero-radius pure-circular certificate with at least 99% polarization
retention. -/
def rightCircularConeAlignedCertificate : ConeAlignedFullStokesCertificate := {
  sourceHash := expectedConeAlignedFullStokesSourceHash
  modelHash := expectedConeAlignedFullStokesModelHash
  raw := rightCircularBoundaryRobustCertificate
  polarizationScale := rightCircularRetention
  output := ![
    .centered 1 (1 / 500000),
    .centered 0 (rightCircularRetention * (1 / 500000)),
    .centered 0 (rightCircularRetention * (1 / 500000)),
    .centered rightCircularRetention
      (rightCircularRetention * (1 / 500000))
  ]
  physicalityMarginLower := 0
  reconstructionLInfUpper := 1 / 100000
  reconstructionL1Upper := 1 / 50000
  arithmeticSemantics := .exactRational
  producerVersion := "hand-authored-cone-aligned-boundary/1"
}

example : FullStokesRobustCertificateChecker.check
    rightCircularBoundaryRobustCertificate = false := by
  native_decide

example : ConeAlignedFullStokesChecker.check
    rightCircularConeAlignedCertificate = true := by
  native_decide

def leftCircularBoundaryTruth : RationalStokes :=
  { s0 := 1, s1 := 0, s2 := 0, s3 := -1 }

def leftCircularBoundaryRawCertificate :
    FullStokesRobustReconstructionCertificate := {
  rightCircularBoundaryRobustCertificate with
  inputMeasurement := fun channel =>
    .centered (fullStokesIdealMeasure leftCircularBoundaryTruth channel)
      (1 / 1000000)
  truth := leftCircularBoundaryTruth
  output := ![
    .centered 1 (1 / 500000),
    .centered 0 (1 / 500000),
    .centered 0 (1 / 500000),
    .centered (-1) (1 / 500000)
  ]
  producerVersion := "hand-authored-full-stokes-left-boundary/1"
}

def leftCircularConeAlignedCertificate : ConeAlignedFullStokesCertificate := {
  rightCircularConeAlignedCertificate with
  raw := leftCircularBoundaryRawCertificate
  output := ![
    .centered 1 (1 / 500000),
    .centered 0 (rightCircularRetention * (1 / 500000)),
    .centered 0 (rightCircularRetention * (1 / 500000)),
    .centered (-rightCircularRetention)
      (rightCircularRetention * (1 / 500000))
  ]
  producerVersion := "hand-authored-cone-aligned-left-boundary/1"
}

example : FullStokesRobustCertificateChecker.check
    leftCircularBoundaryRawCertificate = false := by
  native_decide

example : ConeAlignedFullStokesChecker.check
    leftCircularConeAlignedCertificate = true := by
  native_decide

/-- Unit scale leaves the raw boundary box unchanged, so it still cannot pass
the physicality check under positive independent noise. -/
def unitScaleBoundaryCertificate : ConeAlignedFullStokesCertificate := {
  rightCircularConeAlignedCertificate with
  polarizationScale := 1
  output := rightCircularBoundaryRobustCertificate.output
  reconstructionLInfUpper := 1 / 500000
  reconstructionL1Upper := 1 / 125000
}

/-- Retention below the checked 99% policy is rejected even if other fields are
left untouched. -/
def underRetentionBoundaryCertificate : ConeAlignedFullStokesCertificate := {
  rightCircularConeAlignedCertificate with polarizationScale := 98 / 100
}

def tamperedConeAlignedOutputCertificate : ConeAlignedFullStokesCertificate := {
  rightCircularConeAlignedCertificate with
  output := fun coordinate =>
    if coordinate = 3 then .point 1
    else rightCircularConeAlignedCertificate.output coordinate
}

def zeroRadiusConeAlignedCertificate : ConeAlignedFullStokesCertificate := {
  rightCircularConeAlignedCertificate with
  raw := circularZeroRadiusCertificate
}

example : ConeAlignedFullStokesChecker.check
    unitScaleBoundaryCertificate = false := by
  native_decide

example : ConeAlignedFullStokesChecker.check
    underRetentionBoundaryCertificate = false := by
  native_decide

example : ConeAlignedFullStokesChecker.check
    tamperedConeAlignedOutputCertificate = false := by
  native_decide

example : ConeAlignedFullStokesChecker.check
    zeroRadiusConeAlignedCertificate = false := by
  native_decide

/-- An accepted Boolean check entails the exact-real guarantee for every
admitted modulation matrix and channel-noise vector. -/
example (actual : FullStokesModulation (Fin 6))
    (noise : IdealSixAnalyzer.Measurement)
    (hRealization :
      rightCircularConeAlignedCertificate.raw.AdmissibleRealization actual noise) :
    rightCircularConeAlignedCertificate.ExactRealGuarantee
      (rightCircularConeAlignedCertificate.actualMeasurement actual noise) :=
  ConeAlignedFullStokesChecker.check_exactRealGuarantee
    (by native_decide) actual noise hRealization

end LeanPolar
