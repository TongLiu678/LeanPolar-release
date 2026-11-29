module

public import LeanPolar.Verification.FullStokesRobustCertificate

/-! # Boolean checker for six-state full-Stokes uncertainty certificates -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace FullStokesRobustCertificateChecker

def check (certificate : FullStokesRobustReconstructionCertificate) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff
    {certificate : FullStokesRobustReconstructionCertificate} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : FullStokesRobustReconstructionCertificate}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_output_box_physical_real
    {certificate : FullStokesRobustReconstructionCertificate}
    (hCheck : check certificate = true) {estimate : Stokes}
    (hEstimate : RealStokesInBox estimate certificate.output) :
    estimate.Physical :=
  (check_sound hCheck).outputBoxPhysicalReal hEstimate

end FullStokesRobustCertificateChecker

end Verification

end LeanPolar
