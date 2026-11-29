module

public import LeanPolar.Verification.ConeEnclosure
public import LeanPolar.Verification.RealIntervalLDLTChecker
public import LeanPolar.Verification.MuellerIntervalLDLHCertificate
public import LeanPolar.Verification.MuellerZeroAwareIntervalLDLHCertificate

/-!
# Common cone-certificate adapters for interval factorization artifacts

These are intentionally thin adapters to the existing `ConeCertificateSpec`
kernel.  The real `LDLᵀ` path targets the dimension-generic real PSD cone;
the Mueller `LDLᴴ` path targets only the preimage covariance-admissibility
cone fixed by `muellerToCoherency`.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- An accepted real interval `LDLᵀ` artifact is itself an executable PSD
enclosure decision. -/
def realIntervalLDLTCertificateEnclosureDecision (n : Nat) :
    ConeEnclosureDecision (RealIntervalLDLTCertificate n) where
  Safe := RealIntervalLDLTCertificate.Valid
  safeDecidable := fun _ => inferInstance

/-- Shared-cone enclosure view of the real interval `LDLᵀ` checker. -/
noncomputable def realIntervalLDLTCertificateEnclosure (n : Nat) :
    ConeEnclosureSpec (Matrix (Fin n) (Fin n) ℝ)
      (RealIntervalLDLTCertificate n)
      (realIntervalLDLTCertificateEnclosureDecision n) where
  cone := realMatrixPSDCone (Fin n)
  Contains certificate state :=
    SymmetricRealMatrixInBox state certificate.data.targetBox
  safe_sound := by
    intro certificate state hValid hContains
    rw [mem_realMatrixPSDCone]
    exact hValid.posSemidef hContains

/-- Complete-certificate projection for the real interval `LDLᵀ` path. -/
def realIntervalLDLTConeCertificateDecision (n : Nat) :
    ConeCertificateDecision (RealIntervalLDLTCertificate n)
      (RealIntervalLDLTCertificate n) where
  payload := id
  Valid := RealIntervalLDLTCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := realIntervalLDLTCertificateEnclosureDecision n

/-- Non-vacuous common certificate specification for exact-real symmetric
matrix boxes checked by recursive interval `LDLᵀ`. -/
noncomputable def realIntervalLDLTConeCertificateSpec (n : Nat) :
    ConeCertificateSpec (Matrix (Fin n) (Fin n) ℝ)
      (RealIntervalLDLTCertificate n) (RealIntervalLDLTCertificate n)
      (realIntervalLDLTConeCertificateDecision n) where
  enclosure := realIntervalLDLTCertificateEnclosure n
  valid_safe := fun hValid => hValid
  valid_nonempty := RealIntervalLDLTCertificate.Valid.nonempty

/-- An accepted Mueller interval artifact is an executable decision for the
original real Mueller-coordinate payload. -/
def muellerIntervalLDLHCertificateEnclosureDecision :
    ConeEnclosureDecision MuellerIntervalLDLHCertificate where
  Safe := MuellerIntervalLDLHCertificate.Valid
  safeDecidable := fun _ => inferInstance

/-- Enclosure view targeting exactly the covariance-admissibility cone. -/
noncomputable def muellerIntervalLDLHCertificateEnclosure :
    ConeEnclosureSpec MuellerMatrix MuellerIntervalLDLHCertificate
      muellerIntervalLDLHCertificateEnclosureDecision where
  cone := muellerCovarianceAdmissibleCone
  Contains certificate M :=
    MuellerMatrixInBox M certificate.data.targetBox
  safe_sound := by
    intro certificate M hValid hContains
    rw [mem_muellerCovarianceAdmissibleCone]
    exact hValid.covarianceAdmissible hContains

/-- Complete-certificate projection for the Mueller covariance path. -/
def muellerIntervalLDLHConeCertificateDecision :
    ConeCertificateDecision MuellerIntervalLDLHCertificate
      MuellerIntervalLDLHCertificate where
  payload := id
  Valid := MuellerIntervalLDLHCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := muellerIntervalLDLHCertificateEnclosureDecision

/-- Non-vacuous common certificate specification for original real Mueller
boxes whose recomputed covariance boxes pass exact interval `LDLᴴ`. -/
noncomputable def muellerIntervalLDLHConeCertificateSpec :
    ConeCertificateSpec MuellerMatrix MuellerIntervalLDLHCertificate
      MuellerIntervalLDLHCertificate
      muellerIntervalLDLHConeCertificateDecision where
  enclosure := muellerIntervalLDLHCertificateEnclosure
  valid_safe := fun hValid => hValid
  valid_nonempty := MuellerIntervalLDLHCertificate.Valid.nonempty

/-- An accepted Mueller schema-v2 zero-aware artifact is an executable decision
for the original real Mueller-coordinate payload. -/
def muellerZeroAwareIntervalLDLHCertificateEnclosureDecision :
    ConeEnclosureDecision MuellerZeroAwareIntervalLDLHCertificate where
  Safe := MuellerZeroAwareIntervalLDLHCertificate.Valid
  safeDecidable := fun _ => inferInstance

/-- Enclosure view for the zero-aware covariance-admissibility cone. -/
noncomputable def muellerZeroAwareIntervalLDLHCertificateEnclosure :
    ConeEnclosureSpec MuellerMatrix MuellerZeroAwareIntervalLDLHCertificate
      muellerZeroAwareIntervalLDLHCertificateEnclosureDecision where
  cone := muellerCovarianceAdmissibleCone
  Contains certificate M :=
    MuellerMatrixInBox M certificate.data.targetBox
  safe_sound := by
    intro certificate M hValid hContains
    rw [mem_muellerCovarianceAdmissibleCone]
    exact hValid.covarianceAdmissible hContains

/-- Complete-certificate projection for the Mueller zero-aware path. -/
def muellerZeroAwareIntervalLDLHConeCertificateDecision :
    ConeCertificateDecision MuellerZeroAwareIntervalLDLHCertificate
      MuellerZeroAwareIntervalLDLHCertificate where
  payload := id
  Valid := MuellerZeroAwareIntervalLDLHCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := muellerZeroAwareIntervalLDLHCertificateEnclosureDecision

/-- Non-vacuous common certificate specification for original real Mueller
boxes whose recomputed covariance boxes pass zero-aware interval `LDLᴴ`. -/
noncomputable def muellerZeroAwareIntervalLDLHConeCertificateSpec :
    ConeCertificateSpec MuellerMatrix MuellerZeroAwareIntervalLDLHCertificate
      MuellerZeroAwareIntervalLDLHCertificate
      muellerZeroAwareIntervalLDLHConeCertificateDecision where
  enclosure := muellerZeroAwareIntervalLDLHCertificateEnclosure
  valid_safe := fun hValid => hValid
  valid_nonempty := MuellerZeroAwareIntervalLDLHCertificate.Valid.nonempty

end Verification

end LeanPolar
