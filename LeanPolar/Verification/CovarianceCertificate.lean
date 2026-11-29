module

public import LeanPolar.Verification.CovarianceConeEnclosure

/-! # Proof-carrying covariance-box certificate schema -/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Hash of the source-manifest file for the exact-real covariance enclosure
specification.  The manifest deliberately excludes this schema file to avoid a
self-referential hash. -/
def expectedCovarianceCertificateSourceHash : String :=
  "9f2d69e46359160e8c3af0f26ab7493c91a4a07b1332dd0ed2b99f3ee5b50987"

/-- Small serializable object emitted by an untrusted covariance-box producer. -/
structure CovarianceBoxCertificate3 where
  sourceHash : String
  box : RationalCovarianceBox3
  producerVersion : String

namespace CovarianceBoxCertificate3

/-- Logical specification independently recomputed by the Lean checker. -/
def Valid (certificate : CovarianceBoxCertificate3) : Prop :=
  certificate.sourceHash = expectedCovarianceCertificateSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    CovarianceBoxSafe3 certificate.box

instance (certificate : CovarianceBoxCertificate3) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

end CovarianceBoxCertificate3

end Verification

end LeanPolar
