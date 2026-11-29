module

public import LeanPolar.Verification.ConeEnclosure
public import LeanPolar.Verification.ComplexIntervalLDLHChecker
public import LeanPolar.Cone.Basic

/-!
# Common cone-certificate adapters for direct complex interval `LDLᴴ`

These adapters expose the dimension-generic Hermitian PSD cone through the
shared `ConeCertificateSpec` kernel.  They target exact-complex rectangle boxes
checked by recursive interval `LDLᴴ`, including zero-aware traces, and make no
Mueller-specific claim.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

open scoped ComplexOrder

/-- An accepted complex interval artifact is an executable PSD enclosure
decision for its serialized Hermitian rectangle payload. -/
def complexIntervalLDLHCertificateEnclosureDecision (n : Nat) :
    ConeEnclosureDecision (ComplexIntervalLDLHCertificate n) where
  Safe := ComplexIntervalLDLHCertificate.Valid
  safeDecidable := fun _ => inferInstance

/-- Enclosure view targeting the dimension-generic Hermitian PSD cone. -/
noncomputable def complexIntervalLDLHCertificateEnclosure (n : Nat) :
    ConeEnclosureSpec (Matrix (Fin n) (Fin n) ℂ)
      (ComplexIntervalLDLHCertificate n)
      (complexIntervalLDLHCertificateEnclosureDecision n) where
  cone := hermitianMatrixPSDCone (Fin n)
  Contains certificate state :=
    HermitianComplexMatrixInBox state certificate.data.targetBox
  safe_sound := by
    intro certificate state hValid hContains
    rw [mem_hermitianMatrixPSDCone]
    exact hValid.posSemidef hContains

/-- Complete-certificate projection for the direct complex interval `LDLᴴ`
path. -/
def complexIntervalLDLHConeCertificateDecision (n : Nat) :
    ConeCertificateDecision (ComplexIntervalLDLHCertificate n)
      (ComplexIntervalLDLHCertificate n) where
  payload := id
  Valid := ComplexIntervalLDLHCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := complexIntervalLDLHCertificateEnclosureDecision n

/-- Non-vacuous common certificate specification for exact-complex Hermitian
matrix boxes checked by recursive interval `LDLᴴ`. -/
noncomputable def complexIntervalLDLHConeCertificateSpec (n : Nat) :
    ConeCertificateSpec (Matrix (Fin n) (Fin n) ℂ)
      (ComplexIntervalLDLHCertificate n) (ComplexIntervalLDLHCertificate n)
      (complexIntervalLDLHConeCertificateDecision n) where
  enclosure := complexIntervalLDLHCertificateEnclosure n
  valid_safe := fun hValid => hValid
  valid_nonempty := ComplexIntervalLDLHCertificate.Valid.nonempty

end Verification

end LeanPolar
