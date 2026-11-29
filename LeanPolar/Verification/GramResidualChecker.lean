module

public import LeanPolar.Verification.GramResidualCertificate

/-! # Total Boolean checker for Gram plus checked PSD-residual certificates -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace GramResidualCertificateChecker

/-- Total exact-rational checker. -/
def check {n k : Nat} (certificate : GramResidualCertificate n k) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {n k : Nat}
    {certificate : GramResidualCertificate n k} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

/-- Every accepted certificate contains a symmetric exact-real target
matrix. -/
theorem check_nonempty {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hCheck : check certificate = true) :
    ∃ state, SymmetricRealMatrixInBox state certificate.box := by
  exact gramResidualBoxSafe_nonempty (check_sound hCheck).safe

/-- The positive-diagonal-width certificate policy entails two distinct
symmetric exact-real target matrices. -/
theorem check_nonsingleton {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hCheck : check certificate = true) :
    ∃ left right,
      SymmetricRealMatrixInBox left certificate.box ∧
      SymmetricRealMatrixInBox right certificate.box ∧ left ≠ right := by
  have hValid := check_sound hCheck
  exact gramResidualBoxSafe_nonsingleton hValid.safe
    hValid.positiveDiagonalWidth

/-- Every symmetric exact-real target matrix in an accepted target box is
positive semidefinite. -/
theorem check_posSemidef {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hCheck : check certificate = true)
    {state : Matrix (Fin n) (Fin n) ℝ}
    (hContains : SymmetricRealMatrixInBox state certificate.box) :
    state.PosSemidef := by
  exact gramResidualBoxSafe_posSemidef (check_sound hCheck).safe hContains

end GramResidualCertificateChecker

end Verification

end LeanPolar
