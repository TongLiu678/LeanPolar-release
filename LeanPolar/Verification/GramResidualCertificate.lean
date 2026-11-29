module

public import LeanPolar.Verification.GramResidualEnclosure

/-! # Proof-carrying Gram plus checked PSD-residual certificate schema -/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Hash of the checked source manifest.  The certificate and checker modules
are excluded from that manifest to avoid self-reference. -/
def expectedGramResidualCertificateSourceHash : String :=
  "f4d0cc187188ca3baf234aa5fb2001fa3f5bd88d9d5a743b422c26002e7d0849"

/-- Finite-input identity expected from the untrusted reference producer.  It
means that IEEE-754 binary64 hexadecimal inputs were lifted exactly to
rationals before certificate packaging; it is not a refinement theorem for a
floating-point runtime. -/
def expectedGramResidualProducerArithmetic : String :=
  "ieee754-binary64-hex-exact-rational-lift-v1"

/-- Lowercase hexadecimal character accepted in an identified SHA-256 value. -/
def LowerHexCharacter (character : Char) : Prop :=
  ('0' ≤ character ∧ character ≤ '9') ∨
    ('a' ≤ character ∧ character ≤ 'f')

instance (character : Char) : Decidable (LowerHexCharacter character) := by
  unfold LowerHexCharacter
  infer_instance

/-- Syntactic format checked for artifact identities.  Cryptographic hashing
is performed outside Lean and the resulting identifier remains metadata, not a
soundness premise. -/
def SHA256IdentifierFormat (identifier : String) : Prop :=
  identifier.length = 64 ∧
    ∀ character ∈ identifier.toList, LowerHexCharacter character

instance (identifier : String) : Decidable (SHA256IdentifierFormat identifier) := by
  unfold SHA256IdentifierFormat
  infer_instance

/-- Serializable exact-rational certificate with type-level dimensions. -/
structure GramResidualCertificate (n k : Nat) where
  sourceHash : String
  box : RationalMatrixBox (Fin n)
  factor : RationalGramFactor (Fin n) (Fin k)
  residualBox : RationalMatrixBox (Fin n)
  producerVersion : String
  producerArtifactHash : String
  producerArithmetic : String

namespace GramResidualCertificate

def enclosure {n k : Nat} (certificate : GramResidualCertificate n k) :
    RationalGramResidualEnclosure (Fin n) (Fin k) :=
  ⟨certificate.box, certificate.factor, certificate.residualBox⟩

/-- Logical specification independently recomputed by the Lean checker. -/
def Valid {n k : Nat} (certificate : GramResidualCertificate n k) : Prop :=
  certificate.sourceHash = expectedGramResidualCertificateSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.producerArtifactHash ∧
    certificate.producerArithmetic = expectedGramResidualProducerArithmetic ∧
    0 < n ∧ 0 < k ∧
    MatrixBoxHasPositiveDiagonalWidth certificate.residualBox ∧
    GramResidualBoxSafe certificate.enclosure

instance {n k : Nat} (certificate : GramResidualCertificate n k) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.positiveDiagonalWidth {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hValid : certificate.Valid) :
    MatrixBoxHasPositiveDiagonalWidth certificate.residualBox :=
  hValid.2.2.2.2.2.2.1

theorem Valid.safe {n k : Nat}
    {certificate : GramResidualCertificate n k}
    (hValid : certificate.Valid) :
    GramResidualBoxSafe certificate.enclosure :=
  hValid.2.2.2.2.2.2.2

end GramResidualCertificate

end Verification

end LeanPolar
