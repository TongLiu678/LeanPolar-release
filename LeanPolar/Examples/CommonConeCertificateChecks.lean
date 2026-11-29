module

public import LeanPolar.Examples.Binary64GramWitnessChecks
public import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public import LeanPolar.Verification.ConeCertificateAdapters
public import LeanPolar.Verification.HermitianConeCertificateAdapters
public import LeanPolar.Examples.ComplexIntervalLDLHGeneratedChecks
public meta import LeanPolar.Examples.ComplexIntervalLDLHGeneratedChecks
public meta import LeanPolar.Examples.Binary64GramWitnessChecks
public meta import LeanPolar.Examples.ConeAlignedFullStokesCertificateChecks
public meta import LeanPolar.Verification.ConeCertificateAdapters
public meta import LeanPolar.Verification.HermitianConeCertificateAdapters

/-! # Shared complete-certificate interface regression checks -/

@[expose] public section

namespace LeanPolar

open Verification
open scoped ComplexOrder

example : ConeCertificateChecker.check coneAlignedFullStokesCertificateDecision
    rightCircularConeAlignedCertificate = true := by
  native_decide

example : ConeCertificateChecker.check coneAlignedFullStokesCertificateDecision
    leftCircularConeAlignedCertificate = true := by
  native_decide

example :
    ∃ state, RealStokesInBox state rightCircularConeAlignedCertificate.output := by
  exact ConeCertificateChecker.nonempty_of_check (spec :=
    coneAlignedFullStokesCertificateSpec)
    (decision := coneAlignedFullStokesCertificateDecision)
    (certificate := rightCircularConeAlignedCertificate) (by native_decide)

example {state : Stokes}
    (hContains : RealStokesInBox state rightCircularConeAlignedCertificate.output) :
    state.Physical := by
  have hCone : state ∈ stokesPhysicalCone :=
    ConeCertificateChecker.mem_cone_of_check
      (spec := coneAlignedFullStokesCertificateSpec)
      (decision := coneAlignedFullStokesCertificateDecision)
      (certificate := rightCircularConeAlignedCertificate)
      (by native_decide) hContains
  exact mem_stokesPhysicalCone.mp hCone

example : ConeCertificateChecker.check
    (binary64CenterRadiusCertificateDecision 3 3) finiteWitnessN3 = true := by
  native_decide

/-- The outward target-box adapter is retained separately from the narrower
declared center-radius adapter; the two `Contains` relations are not conflated. -/
example : ConeCertificateChecker.check
    (binary64GramResidualTargetCertificateDecision 3 3) finiteWitnessN3 = true := by
  native_decide

example :
    ∃ state, SymmetricRealMatrixInBox state finiteWitnessN3.data.targetBox := by
  exact ConeCertificateChecker.nonempty_of_check
    (spec := binary64GramResidualTargetCertificateSpec 3 3)
    (decision := binary64GramResidualTargetCertificateDecision 3 3)
    (certificate := finiteWitnessN3) (by native_decide)

/-- Direct complex interval `LDLᴴ` certificates use the Hermitian PSD cone
adapter without any Mueller-specific interpretation. -/
example : ConeCertificateChecker.check
    (complexIntervalLDLHConeCertificateDecision 2) generatedComplexLDLH2 = true := by
  native_decide

example :
    ∃ state, HermitianComplexMatrixInBox state generatedComplexLDLH2.data.targetBox := by
  exact ConeCertificateChecker.nonempty_of_check
    (spec := complexIntervalLDLHConeCertificateSpec 2)
    (decision := complexIntervalLDLHConeCertificateDecision 2)
    (certificate := generatedComplexLDLH2) (by native_decide)

example {state : Matrix (Fin 2) (Fin 2) ℂ}
    (hContains : HermitianComplexMatrixInBox state generatedComplexLDLH2.data.targetBox) :
    state.PosSemidef := by
  have hCone : state ∈ hermitianMatrixPSDCone (Fin 2) :=
    ConeCertificateChecker.mem_cone_of_check
      (spec := complexIntervalLDLHConeCertificateSpec 2)
      (decision := complexIntervalLDLHConeCertificateDecision 2)
      (certificate := generatedComplexLDLH2)
      (by native_decide) hContains
  exact mem_hermitianMatrixPSDCone.mp hCone

example : ConeCertificateChecker.check
    (binary64CenterRadiusCertificateDecision 3 3) finiteWitnessStaleSource = false := by
  native_decide

example : ConeCertificateChecker.check coneAlignedFullStokesCertificateDecision
    tamperedConeAlignedOutputCertificate = false := by
  native_decide

example :
    ∃ state,
      state.IsHermitian ∧ finiteWitnessN3.data.CenterRadiusContainsReal state := by
  exact ConeCertificateChecker.nonempty_of_check
    (spec := binary64CenterRadiusCertificateSpec 3 3)
    (decision := binary64CenterRadiusCertificateDecision 3 3)
    (certificate := finiteWitnessN3) (by native_decide)

example {state : Matrix (Fin 3) (Fin 3) ℝ}
    (hContains : state.IsHermitian ∧
      finiteWitnessN3.data.CenterRadiusContainsReal state) :
    state.PosSemidef := by
  have hCone : state ∈ realMatrixPSDCone (Fin 3) :=
    ConeCertificateChecker.mem_cone_of_check
      (spec := binary64CenterRadiusCertificateSpec 3 3)
      (decision := binary64CenterRadiusCertificateDecision 3 3)
      (certificate := finiteWitnessN3)
      (by native_decide) hContains
  exact mem_realMatrixPSDCone.mp hCone

example :
    ∃ state, state.IsHermitian ∧
      finiteWitnessN3.data.CenterRadiusContainsReal state := by
  exact Binary64GramWitnessCertificateChecker.check_centerRadius_nonempty
    (by native_decide)

example :
    ∃ left right,
      (left.IsHermitian ∧ finiteWitnessN3.data.CenterRadiusContainsReal left) ∧
      (right.IsHermitian ∧ finiteWitnessN3.data.CenterRadiusContainsReal right) ∧
      left ≠ right := by
  exact Binary64GramWitnessCertificateChecker.check_centerRadius_nonsingleton
    (by native_decide)

/-- This keeps the old outward target box but removes every declared
center-radius uncertainty.  The strengthened checker rejects it specifically
because a successful uncertainty certificate must describe a non-point set. -/
def finiteWitnessZeroCenterRadius : Binary64GramWitnessCertificate 3 3 :=
  { finiteWitnessN3 with
    data := { finiteWitnessN3.data with radiusBits := fun _ _ => 0 } }

example : ¬ finiteWitnessZeroCenterRadius.data.CenterRadiusHasPositiveDiagonalRadius := by
  native_decide

example : Binary64GramWitnessCertificateChecker.check
    finiteWitnessZeroCenterRadius = false := by
  native_decide

example : ConeCertificateChecker.check
    (binary64CenterRadiusCertificateDecision 3 3)
    finiteWitnessZeroCenterRadius = false := by
  native_decide

example :
    ∃ state,
      (state.IsHermitian ∧ finiteWitnessN3.data.CenterRadiusContainsReal state) ∧
      state ∈ realMatrixPSDCone (Fin 3) := by
  exact ConeCertificateChecker.exists_mem_cone_of_check
    (spec := binary64CenterRadiusCertificateSpec 3 3)
    (decision := binary64CenterRadiusCertificateDecision 3 3)
    (certificate := finiteWitnessN3) (by native_decide)

/-- This only checks the generic four-dimensional complex PSD target.  It is
deliberately not named or interpreted as Mueller physicality. -/
example : (0 : ComplexMatrix4) ∈ hermitianPSDCone4 := by
  rw [mem_hermitianPSDCone4]
  exact Matrix.PosSemidef.zero

end LeanPolar
