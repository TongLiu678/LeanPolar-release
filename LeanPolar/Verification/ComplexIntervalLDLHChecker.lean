module

public import LeanPolar.Verification.ComplexIntervalLDLHCertificate

/-! # Total checker and exact-complex soundness for interval `LDLᴴ` artifacts -/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace ComplexIntervalLDLHCertificateChecker

def check {n : Nat} (certificate : ComplexIntervalLDLHCertificate n) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_nonempty {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hCheck : check certificate = true) :
    ∃ state, HermitianComplexMatrixInBox state certificate.data.targetBox :=
  (check_sound hCheck).nonempty

theorem check_posSemidef {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hCheck : check certificate = true)
    {state : Matrix (Fin n) (Fin n) ℂ}
    (hContains : HermitianComplexMatrixInBox state certificate.data.targetBox) :
    state.PosSemidef :=
  (check_sound hCheck).posSemidef hContains

/-- Paper-facing conjunction: acceptance is non-vacuous and sound for the
whole Hermitian exact-complex target box. -/
theorem check_nonempty_and_all_posSemidef {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hCheck : check certificate = true) :
    (∃ state, HermitianComplexMatrixInBox state certificate.data.targetBox) ∧
      ∀ state, HermitianComplexMatrixInBox state certificate.data.targetBox →
        state.PosSemidef := by
  exact ⟨check_nonempty hCheck, fun _ hContains =>
    check_posSemidef hCheck hContains⟩

end ComplexIntervalLDLHCertificateChecker

end Verification

end LeanPolar
