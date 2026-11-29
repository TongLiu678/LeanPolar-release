module

public import LeanPolar.Verification.CovarianceCertificate

/-! # Total Boolean checker for covariance-box certificates -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace CovarianceCertificateChecker3

/-- Total exact-rational checker. -/
def check (certificate : CovarianceBoxCertificate3) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {certificate : CovarianceBoxCertificate3} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : CovarianceBoxCertificate3}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

/-- Every accepted certificate contains at least one symmetric exact-real
matrix. -/
theorem check_nonempty {certificate : CovarianceBoxCertificate3}
    (hCheck : check certificate = true) :
    ∃ state, SymmetricRealMatrixInBox state certificate.box :=
  covarianceBoxSafe3_nonempty (check_sound hCheck).2.2

/-- A checked box entails PSD for every symmetric exact-real matrix it
contains. -/
theorem check_posSemidef {certificate : CovarianceBoxCertificate3}
    (hCheck : check certificate = true) {state : Covariance3}
    (hContains : SymmetricRealMatrixInBox state certificate.box) :
    state.PosSemidef := by
  have hSafe : CovarianceBoxSafe3 certificate.box := (check_sound hCheck).2.2
  have hCone : state ∈ covariancePSDCone3 :=
    covarianceBoxEnclosure3.safe_sound hSafe hContains
  exact mem_covariancePSDCone3.mp hCone

end CovarianceCertificateChecker3

end Verification

end LeanPolar
