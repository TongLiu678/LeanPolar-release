module

public import LeanPolar.Verification.ConeCertificateAdapters
public import LeanPolar.Verification.FiniteHullCertificate
public import LeanPolar.Verification.MuellerConeCertificateAdapters

/-!
# Point adapters for finite convex-hull cone certificates

This module supplies explicit deterministic points for the existing Stokes
Lorentz-cone and Mueller covariance-PSD certificate paths.  These adapters do
not use choice:

* a cone-aligned full-Stokes certificate selects the lower-endpoint witness
  already used to prove that its output box is nonempty; and
* a Mueller interval `LDLᴴ` certificate selects its explicit exact-rational
  witness after embedding it into the repository's real Mueller coordinates.

The point adapters change neither certificate validity nor cone semantics.
They only provide the vertex-selection datum required by
`FiniteHullCertificate` and continue to reuse the common
`ConeCertificateSpec` interface.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Explicit point selection for the physical Stokes/Lorentz-cone certificate
path.  The selected state is the deterministic lower-endpoint witness of the
checked rational output box. -/
noncomputable def coneAlignedFullStokesCertificatePointSpec :
    ConeCertificatePointSpec Stokes ConeAlignedFullStokesCertificate
      RationalStokesBox coneAlignedFullStokesCertificateDecision where
  certificateSpec := coneAlignedFullStokesCertificateSpec
  point := fun certificate => stokesBoxWitness certificate.output
  point_contains := by
    intro certificate hValid
    change RealStokesInBox (stokesBoxWitness certificate.output)
      certificate.output
    exact stokesBoxWitness_mem hValid.outputBoxSafe.1

/-- Explicit point selection for the Mueller covariance-admissibility
certificate path.  The point is the certificate's checked exact-rational
Mueller witness, not a witness extracted from an existential theorem. -/
noncomputable def muellerIntervalLDLHCertificatePointSpec :
    ConeCertificatePointSpec MuellerMatrix MuellerIntervalLDLHCertificate
      MuellerIntervalLDLHCertificate
      muellerIntervalLDLHConeCertificateDecision where
  certificateSpec := muellerIntervalLDLHConeCertificateSpec
  point := fun certificate => certificate.data.witnessReal
  point_contains := by
    intro certificate hValid
    change MuellerMatrixInBox certificate.data.witnessReal
      certificate.data.targetBox
    exact hValid.witnessValid.real_in_targetBox

/-- Explicit point selection for the zero-aware Mueller covariance-admissibility
certificate path.  As in the strict adapter above, the selected point is the
certificate's serialized real Mueller witness; zero-aware `LDLᴴ` acceptance
changes only the validity predicate, not the point or its box-membership
proof. -/
noncomputable def muellerZeroAwareIntervalLDLHCertificatePointSpec :
    ConeCertificatePointSpec MuellerMatrix MuellerZeroAwareIntervalLDLHCertificate
      MuellerZeroAwareIntervalLDLHCertificate
      muellerZeroAwareIntervalLDLHConeCertificateDecision where
  certificateSpec := muellerZeroAwareIntervalLDLHConeCertificateSpec
  point := fun certificate => certificate.data.witnessReal
  point_contains := by
    intro certificate hValid
    change MuellerMatrixInBox certificate.data.witnessReal
      certificate.data.targetBox
    exact hValid.witnessValid.real_in_targetBox

end Verification

end LeanPolar
