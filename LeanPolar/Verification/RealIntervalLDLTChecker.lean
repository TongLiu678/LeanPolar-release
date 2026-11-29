module

public import LeanPolar.Verification.RealIntervalLDLTCertificate

/-! # Total checker and exact-real soundness for interval `LDLᵀ` artifacts -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace RealIntervalLDLTCertificateChecker

def check {n : Nat} (certificate : RealIntervalLDLTCertificate n) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {n : Nat}
    {certificate : RealIntervalLDLTCertificate n} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_nonempty {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hCheck : check certificate = true) :
    ∃ state, SymmetricRealMatrixInBox state certificate.data.targetBox :=
  (check_sound hCheck).nonempty

theorem check_posSemidef {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hCheck : check certificate = true)
    {state : Matrix (Fin n) (Fin n) ℝ}
    (hContains : SymmetricRealMatrixInBox state certificate.data.targetBox) :
    state.PosSemidef :=
  (check_sound hCheck).posSemidef hContains

/-- Paper-facing conjunction: acceptance is non-vacuous and sound for the
whole symmetric target box. -/
theorem check_nonempty_and_all_posSemidef {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hCheck : check certificate = true) :
    (∃ state, SymmetricRealMatrixInBox state certificate.data.targetBox) ∧
      ∀ state, SymmetricRealMatrixInBox state certificate.data.targetBox →
        state.PosSemidef := by
  exact ⟨check_nonempty hCheck, fun _ hContains =>
    check_posSemidef hCheck hContains⟩

end RealIntervalLDLTCertificateChecker

end Verification

end LeanPolar
