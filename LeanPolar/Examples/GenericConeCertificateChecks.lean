module

public import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public import LeanPolar.Verification.StokesConeEnclosure
public meta import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public meta import LeanPolar.Verification.StokesConeEnclosure

/-! # Executable regression checks for the generic cone enclosure interface -/

@[expose] public section

namespace LeanPolar

open Verification

example : Stokes.rightCircular ∈ stokesPhysicalCone := by
  rw [mem_stokesPhysicalCone]
  norm_num [Stokes.rightCircular, Stokes.Physical]

example : Stokes.rightCircular.toCoherency ∈ coherencyPSDCone := by
  rw [mem_coherencyPSDCone, Stokes.toCoherency_posSemidef_iff]
  norm_num [Stokes.rightCircular, Stokes.Physical]

example : ConeEnclosureChecker.check stokesBoxDecision
    rightCircularConeAlignedCertificate.output = true := by
  native_decide

example : ConeEnclosureChecker.check stokesBoxDecision
    leftCircularConeAlignedCertificate.output = true := by
  native_decide

example : ConeEnclosureChecker.check stokesBoxDecision
    rightCircularBoundaryRobustCertificate.output = false := by
  native_decide

/-- Regression for the former vacuity bug: a reversed intensity interval has
no members and must not pass even the low-level Stokes safety decision. -/
def reversedStokesBox : RationalStokesBox :=
  ![⟨1, 0⟩, .point 0, .point 0, .point 0]

example : ConeEnclosureChecker.check stokesBoxDecision reversedStokesBox = false := by
  native_decide

example {estimate : Stokes}
    (hEstimate : RealStokesInBox estimate
      rightCircularConeAlignedCertificate.output) :
    estimate.Physical := by
  have hCone : estimate ∈ stokesPhysicalCone :=
    ConeEnclosureChecker.check_sound (spec := stokesBoxEnclosure)
      (by native_decide) hEstimate
  exact mem_stokesPhysicalCone.mp hCone

end LeanPolar
