module

public import LeanPolar.Verification.Binary64GramWitness
public import LeanPolar.Verification.GramResidualCertificate

/-! # Certificate schema for finite binary64 Gram witnesses -/

@[expose] public section

namespace LeanPolar

namespace Verification

def expectedBinary64GramWitnessSourceHash : String :=
  "85d85c0b46f13394b3a5f805f653dc4c1dedfa2744a36c5914ba072aed5aa0cb"

def expectedBinary64GramWitnessArithmetic : String :=
  "ieee754-binary64-raw-bits-exact-rational-v1"

/-- Serializable proof-carrying finite numerical witness.  Artifact hashes are
identified metadata; the raw scalar fields themselves are checked exactly. -/
structure Binary64GramWitnessCertificate (n k : Nat) where
  sourceHash : String
  data : Binary64GramWitnessData (Fin n) (Fin k)
  producerVersion : String
  solverVersion : String
  inputArtifactHash : String
  solverArtifactHash : String
  producerArithmetic : String

namespace Binary64GramWitnessCertificate

def Valid {n k : Nat} (certificate : Binary64GramWitnessCertificate n k) : Prop :=
  certificate.sourceHash = expectedBinary64GramWitnessSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    certificate.solverVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.inputArtifactHash ∧
    SHA256IdentifierFormat certificate.solverArtifactHash ∧
    certificate.producerArithmetic = expectedBinary64GramWitnessArithmetic ∧
    0 < n ∧ 0 < k ∧ certificate.data.Safe

instance {n k : Nat} (certificate : Binary64GramWitnessCertificate n k) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.safe {n k : Nat}
    {certificate : Binary64GramWitnessCertificate n k}
    (hValid : certificate.Valid) : certificate.data.Safe := by
  rcases hValid with ⟨_source, _producer, _solver, _inputHash,
    _solverHash, _arithmetic, _n, _k, hSafe⟩
  exact hSafe

end Binary64GramWitnessCertificate

end Verification

end LeanPolar
