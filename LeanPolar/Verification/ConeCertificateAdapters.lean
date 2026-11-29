module

public import LeanPolar.Verification.Binary64GramWitnessCertificate
public import LeanPolar.Verification.ConeAlignedFullStokesCertificate
public import LeanPolar.Verification.ConeEnclosure

/-!
# Shared adapters for complete cone certificates

The enclosure layer proves subset soundness.  These adapters additionally bind
serialized certificate validity to its payload and require an explicit member,
so a successful full-certificate check has the same non-vacuous meaning for
both the Stokes Lorentz cone and dimension-generic real PSD enclosures.

This file does not define a Mueller-to-coherency map.  The matrix adapter is a
generic PSD certificate target, not yet a theorem about Mueller physicality.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Executable complete-certificate decision for cone-aligned Stokes boxes. -/
def coneAlignedFullStokesCertificateDecision :
    ConeCertificateDecision ConeAlignedFullStokesCertificate RationalStokesBox where
  payload := ConeAlignedFullStokesCertificate.output
  Valid := ConeAlignedFullStokesCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := stokesBoxDecision

/-- Proof adapter for cone-aligned full-Stokes boxes. -/
noncomputable def coneAlignedFullStokesCertificateSpec :
    ConeCertificateSpec Stokes ConeAlignedFullStokesCertificate
      RationalStokesBox coneAlignedFullStokesCertificateDecision where
  enclosure := stokesBoxEnclosure
  valid_safe := ConeAlignedFullStokesCertificate.Valid.outputBoxSafe
  valid_nonempty := ConeAlignedFullStokesCertificate.Valid.outputBoxNonempty

/-- Executable complete-certificate decision for finite binary64 Gram
witnesses. -/
def binary64GramResidualTargetCertificateDecision (n k : Nat) :
    ConeCertificateDecision (Binary64GramWitnessCertificate n k)
      (RationalGramResidualEnclosure (Fin n) (Fin k)) where
  payload := fun certificate => certificate.data.enclosure
  Valid := Binary64GramWitnessCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := gramResidualBoxDecision (Fin n) (Fin k)

/-- Proof adapter for the finite binary64 Gram-residual proof format.  It is
dimension-generic and makes no Mueller-specific claim. -/
noncomputable def binary64GramResidualTargetCertificateSpec (n k : Nat) :
    ConeCertificateSpec (Matrix (Fin n) (Fin n) ℝ)
      (Binary64GramWitnessCertificate n k)
      (RationalGramResidualEnclosure (Fin n) (Fin k))
      (binary64GramResidualTargetCertificateDecision n k) where
  enclosure := gramResidualBoxEnclosure (Fin n) (Fin k)
  valid_safe := fun hValid => hValid.safe.gramResidualSafe
  valid_nonempty := fun hValid => hValid.safe.nonempty

/-- Executable safety decision for the declared decoded center-radius set. -/
def binary64CenterRadiusDecision (n k : Nat) :
    ConeEnclosureDecision (Binary64GramWitnessData (Fin n) (Fin k)) where
  Safe := Binary64GramWitnessData.Safe
  safeDecidable := fun _ => inferInstance

/-- Cone enclosure whose membership is the declared center-radius uncertainty
set itself, rather than the wider serialized target box. -/
noncomputable def binary64CenterRadiusEnclosure (n k : Nat) :
    ConeEnclosureSpec (Matrix (Fin n) (Fin n) ℝ)
      (Binary64GramWitnessData (Fin n) (Fin k))
      (binary64CenterRadiusDecision n k) where
  cone := realMatrixPSDCone (Fin n)
  Contains data state := state.IsHermitian ∧ data.CenterRadiusContainsReal state
  safe_sound := by
    intro data state hSafe hContains
    rw [mem_realMatrixPSDCone]
    exact hSafe.centerRadius_posSemidef hContains.1 hContains.2

/-- Executable full-certificate decision exposing the declared center-radius
payload. -/
def binary64CenterRadiusCertificateDecision (n k : Nat) :
    ConeCertificateDecision (Binary64GramWitnessCertificate n k)
      (Binary64GramWitnessData (Fin n) (Fin k)) where
  payload := Binary64GramWitnessCertificate.data
  Valid := Binary64GramWitnessCertificate.Valid
  validDecidable := fun _ => inferInstance
  enclosureDecision := binary64CenterRadiusDecision n k

/-- Common non-vacuous certificate adapter for the declared center-radius PSD
set. -/
noncomputable def binary64CenterRadiusCertificateSpec (n k : Nat) :
    ConeCertificateSpec (Matrix (Fin n) (Fin n) ℝ)
      (Binary64GramWitnessCertificate n k)
      (Binary64GramWitnessData (Fin n) (Fin k))
      (binary64CenterRadiusCertificateDecision n k) where
  enclosure := binary64CenterRadiusEnclosure n k
  valid_safe := Binary64GramWitnessCertificate.Valid.safe
  valid_nonempty := fun hValid => hValid.safe.centerRadius_nonempty

end Verification

end LeanPolar
