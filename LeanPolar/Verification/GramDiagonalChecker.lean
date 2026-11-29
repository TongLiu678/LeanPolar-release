module

public import LeanPolar.Verification.GramDiagonalCertificate

/-! # Total Boolean checker for Gram plus diagonal-residual certificates -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace GramDiagonalCertificateChecker

/-- Total exact-rational checker. -/
def check {n k : Nat} (certificate : GramDiagonalCertificate n k) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {n k : Nat}
    {certificate : GramDiagonalCertificate n k} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {n k : Nat}
    {certificate : GramDiagonalCertificate n k}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

/-- Every accepted certificate contains a symmetric exact-real matrix. -/
theorem check_nonempty {n k : Nat}
    {certificate : GramDiagonalCertificate n k}
    (hCheck : check certificate = true) :
    ∃ state, RealMatrixInBox state certificate.box := by
  exact gramDiagonalBoxSafe_nonempty (check_sound hCheck).2.2.2.2.2

/-- The positive-width certificate policy entails two distinct exact-real
matrices in the checked box. -/
theorem check_nonsingleton {n k : Nat}
    {certificate : GramDiagonalCertificate n k}
    (hCheck : check certificate = true) :
    ∃ left right,
      RealMatrixInBox left certificate.box ∧
      RealMatrixInBox right certificate.box ∧ left ≠ right := by
  have hValid := check_sound hCheck
  exact gramDiagonalBoxSafe_nonsingleton hValid.2.2.2.2.2 hValid.2.2.2.2.1

/-- Every exact-real matrix in an accepted box is PSD; accepted boxes enforce
the symmetric Gram-plus-diagonal structure internally. -/
theorem check_posSemidef {n k : Nat}
    {certificate : GramDiagonalCertificate n k}
    (hCheck : check certificate = true) {state : Matrix (Fin n) (Fin n) ℝ}
    (hContains : RealMatrixInBox state certificate.box) :
    state.PosSemidef := by
  exact gramDiagonalBoxSafe_posSemidef (check_sound hCheck).2.2.2.2.2 hContains

end GramDiagonalCertificateChecker

end Verification

end LeanPolar
