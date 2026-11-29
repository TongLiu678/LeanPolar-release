module

public import LeanPolar.Verification.Binary64GramWitnessCertificate

/-! # Total checker and exact-real soundness for finite Gram witnesses -/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace Binary64GramWitnessCertificateChecker

def check {n k : Nat} (certificate : Binary64GramWitnessCertificate n k) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_nonempty {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true) :
    ∃ state, SymmetricRealMatrixInBox state certificate.data.targetBox := by
  exact (check_sound hCheck).safe.nonempty

theorem check_nonsingleton {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true) :
    ∃ left right,
      SymmetricRealMatrixInBox left certificate.data.targetBox ∧
      SymmetricRealMatrixInBox right certificate.data.targetBox ∧ left ≠ right := by
  exact (check_sound hCheck).safe.nonsingleton

theorem check_centerRadius_nonempty {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true) :
    ∃ state, state.IsHermitian ∧
      certificate.data.CenterRadiusContainsReal state := by
  exact (check_sound hCheck).safe.centerRadius_nonempty

theorem check_centerRadius_nonsingleton {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true) :
    ∃ left right,
      (left.IsHermitian ∧ certificate.data.CenterRadiusContainsReal left) ∧
      (right.IsHermitian ∧ certificate.data.CenterRadiusContainsReal right) ∧
      left ≠ right := by
  exact (check_sound hCheck).safe.centerRadius_nonsingleton

theorem check_posSemidef {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true)
    {state : Matrix (Fin n) (Fin n) ℝ}
    (hContains : SymmetricRealMatrixInBox state certificate.data.targetBox) :
    state.PosSemidef := by
  exact (check_sound hCheck).safe.posSemidef hContains

/-- End-to-end theorem from the decoded center-radius specification, not merely
from the already-outward target box. -/
theorem check_centerRadius_posSemidef {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hCheck : check certificate = true)
    {state : Matrix (Fin n) (Fin n) ℝ}
    (hHermitian : state.IsHermitian)
    (hContains : certificate.data.CenterRadiusContainsReal state) :
    state.PosSemidef := by
  exact (check_sound hCheck).safe.centerRadius_posSemidef hHermitian hContains

end Binary64GramWitnessCertificateChecker

end Verification

end LeanPolar
