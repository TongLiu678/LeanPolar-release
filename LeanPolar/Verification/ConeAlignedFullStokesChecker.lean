module

public import LeanPolar.Verification.ConeAlignedFullStokesCertificate

/-! # Boolean checker for cone-aligned full-Stokes certificates -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace ConeAlignedFullStokesChecker

def check (certificate : ConeAlignedFullStokesCertificate) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {certificate : ConeAlignedFullStokesCertificate} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : ConeAlignedFullStokesCertificate}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_output_box_physical_real
    {certificate : ConeAlignedFullStokesCertificate}
    (hCheck : check certificate = true) {estimate : Stokes}
    (hEstimate : RealStokesInBox estimate certificate.output) :
    estimate.Physical :=
  (check_sound hCheck).outputBoxPhysicalReal hEstimate

end ConeAlignedFullStokesChecker

end Verification

end LeanPolar
