module

public import LeanPolar.Verification.RobustCertificate

/-!
# Total Boolean checker for non-point rational uncertainty certificates
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace RobustCertificateChecker

def check (certificate : RobustReconstructionCertificate) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {certificate : RobustReconstructionCertificate} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : RobustReconstructionCertificate}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_output_box_physical {certificate : RobustReconstructionCertificate}
    (hCheck : check certificate = true) {estimate : RationalStokes}
    (hEstimate : estimate.InBox certificate.output) :
    estimate.toReal.Physical :=
  (check_sound hCheck).outputBoxPhysical hEstimate

end RobustCertificateChecker

end Verification

end LeanPolar
