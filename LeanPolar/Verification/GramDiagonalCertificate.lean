module

public import LeanPolar.Verification.GramDiagonalEnclosure

/-! # Proof-carrying Gram plus diagonal-residual certificate schema -/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- Hash of the source manifest for the Gram-diagonal enclosure.  The schema
and checker files are deliberately excluded to avoid a self-reference. -/
def expectedGramDiagonalCertificateSourceHash : String :=
  "b22db0bb238fcead61c7afc67b94d33129c96f32b5d4e5bdb5bd805d3207c229"

/-- Serializable exact-rational certificate with type-level dimensions. -/
structure GramDiagonalCertificate (n k : Nat) where
  sourceHash : String
  box : RationalMatrixBox (Fin n)
  factor : RationalGramFactor (Fin n) (Fin k)
  producerVersion : String

namespace GramDiagonalCertificate

def enclosure {n k : Nat} (certificate : GramDiagonalCertificate n k) :
    RationalGramDiagonalEnclosure (Fin n) (Fin k) :=
  ⟨certificate.box, certificate.factor⟩

/-- Logical specification independently recomputed by the Lean checker. -/
def Valid {n k : Nat} (certificate : GramDiagonalCertificate n k) : Prop :=
  certificate.sourceHash = expectedGramDiagonalCertificateSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    0 < n ∧ 0 < k ∧
    MatrixBoxHasPositiveWidth certificate.box ∧
    GramDiagonalBoxSafe certificate.enclosure

instance {n k : Nat} (certificate : GramDiagonalCertificate n k) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

end GramDiagonalCertificate

end Verification

end LeanPolar
