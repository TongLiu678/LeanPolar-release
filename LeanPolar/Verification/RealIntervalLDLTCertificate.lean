module

public import LeanPolar.Verification.RealIntervalLDLT
public import LeanPolar.Verification.GramResidualCertificate

/-! # Serializable certificate schema for real interval `LDLᵀ` traces -/

@[expose] public section

namespace LeanPolar

namespace Verification

def expectedRealIntervalLDLTSourceHash : String :=
  "e4cd7a6e41fd93b8496a49e2ab21bda3b6d492c03fb7cd5766733bc10def26bb"

def expectedRealIntervalLDLTArithmetic : String :=
  "ieee754-endpoints-exact-rational-recursive-schur-v2"

/-- Raw binary64 target endpoints and an explicit binary64 target member. -/
structure Binary64RealIntervalLDLTData (n : Nat) where
  targetLowerBits : Matrix (Fin n) (Fin n) ℕ
  targetUpperBits : Matrix (Fin n) (Fin n) ℕ
  witnessBits : Matrix (Fin n) (Fin n) ℕ

namespace Binary64RealIntervalLDLTData

def targetBox {n : Nat} (data : Binary64RealIntervalLDLTData n) :
    RationalMatrixBox (Fin n) :=
  fun i j =>
    ⟨binary64ToRat (data.targetLowerBits i j),
      binary64ToRat (data.targetUpperBits i j)⟩

def witness {n : Nat} (data : Binary64RealIntervalLDLTData n) :
    Matrix (Fin n) (Fin n) ℚ :=
  binary64MatrixToRat data.witnessBits

def Finite {n : Nat} (data : Binary64RealIntervalLDLTData n) : Prop :=
  Binary64MatrixFinite data.targetLowerBits ∧
    Binary64MatrixFinite data.targetUpperBits ∧
    Binary64MatrixFinite data.witnessBits

instance {n : Nat} (data : Binary64RealIntervalLDLTData n) :
    Decidable data.Finite := by
  unfold Finite
  infer_instance

/-- The explicit exact-rational witness is symmetric and lies in the target
box.  This is checked independently of the factorization trace. -/
def WitnessValid {n : Nat} (data : Binary64RealIntervalLDLTData n) : Prop :=
  (∀ i j, data.witness i j = data.witness j i) ∧
    (∀ i j,
      (data.targetBox i j).lower ≤ data.witness i j ∧
      data.witness i j ≤ (data.targetBox i j).upper)

instance {n : Nat} (data : Binary64RealIntervalLDLTData n) :
    Decidable data.WitnessValid := by
  unfold WitnessValid
  infer_instance

noncomputable def witnessReal {n : Nat}
    (data : Binary64RealIntervalLDLTData n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (data.witness i j : ℝ)

theorem WitnessValid.real_isHermitian {n : Nat}
    {data : Binary64RealIntervalLDLTData n}
    (hValid : data.WitnessValid) : data.witnessReal.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  simp only [witnessReal, star_trivial]
  exact_mod_cast (hValid.1 j i)

theorem WitnessValid.real_in_targetBox {n : Nat}
    {data : Binary64RealIntervalLDLTData n}
    (hValid : data.WitnessValid) :
    RealMatrixInBox data.witnessReal data.targetBox := by
  intro i j
  rcases hValid.2 i j with ⟨hLower, hUpper⟩
  constructor
  · change ((data.targetBox i j).lower : ℝ) ≤ (data.witness i j : ℝ)
    exact_mod_cast hLower
  · change (data.witness i j : ℝ) ≤ ((data.targetBox i j).upper : ℝ)
    exact_mod_cast hUpper

end Binary64RealIntervalLDLTData

/-- A checked pair of mutually inverse index maps. -/
def RealIntervalLDLTPermutationValid {n : Nat}
    (permutation : SchurIndex n → Fin n)
    (inversePermutation : Fin n → SchurIndex n) : Prop :=
  (∀ i, inversePermutation (permutation i) = i) ∧
    (∀ i, permutation (inversePermutation i) = i)

instance {n : Nat} (permutation : SchurIndex n → Fin n)
    (inversePermutation : Fin n → SchurIndex n) :
    Decidable (RealIntervalLDLTPermutationValid permutation inversePermutation) := by
  unfold RealIntervalLDLTPermutationValid
  infer_instance

/-- Complete proof-carrying artifact.  The Python producer is untrusted; Lean
rechecks finite endpoints, a non-vacuity witness, the permutation and every
recursive interval Schur operation. -/
structure RealIntervalLDLTCertificate (n : Nat) where
  sourceHash : String
  data : Binary64RealIntervalLDLTData n
  permutation : SchurIndex n → Fin n
  inversePermutation : Fin n → SchurIndex n
  trace : RealIntervalLDLTTrace n
  producerVersion : String
  inputArtifactHash : String
  producerArtifactHash : String
  producerArithmetic : String

namespace RealIntervalLDLTCertificate

def permutedTargetBox {n : Nat} (certificate : RealIntervalLDLTCertificate n) :
    RationalMatrixBox (SchurIndex n) :=
  certificate.data.targetBox.submatrix certificate.permutation certificate.permutation

def PermutationValid {n : Nat} (certificate : RealIntervalLDLTCertificate n) : Prop :=
  RealIntervalLDLTPermutationValid certificate.permutation
    certificate.inversePermutation

instance {n : Nat} (certificate : RealIntervalLDLTCertificate n) :
    Decidable certificate.PermutationValid := by
  unfold PermutationValid
  infer_instance

def Valid {n : Nat} (certificate : RealIntervalLDLTCertificate n) : Prop :=
  certificate.sourceHash = expectedRealIntervalLDLTSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.inputArtifactHash ∧
    SHA256IdentifierFormat certificate.producerArtifactHash ∧
    certificate.producerArithmetic = expectedRealIntervalLDLTArithmetic ∧
    0 < n ∧
    certificate.data.Finite ∧
    MatrixBoxOrdered certificate.data.targetBox ∧
    MatrixBoxSymmetryCompatible certificate.data.targetBox ∧
    certificate.data.WitnessValid ∧
    certificate.PermutationValid ∧
    certificate.trace.Valid certificate.permutedTargetBox

instance {n : Nat} (certificate : RealIntervalLDLTCertificate n) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.witnessValid {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hValid : certificate.Valid) : certificate.data.WitnessValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _compatible, hWitness,
    _permutation, _trace⟩
  exact hWitness

theorem Valid.permutationValid {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hValid : certificate.Valid) : certificate.PermutationValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _compatible, _witness,
    hPermutation, _trace⟩
  exact hPermutation

theorem Valid.traceValid {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hValid : certificate.Valid) :
    certificate.trace.Valid certificate.permutedTargetBox := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _compatible, _witness,
    _permutation, hTrace⟩
  exact hTrace

def permutationEquiv {n : Nat} (certificate : RealIntervalLDLTCertificate n)
    (hPermutation : certificate.PermutationValid) : SchurIndex n ≃ Fin n where
  toFun := certificate.permutation
  invFun := certificate.inversePermutation
  left_inv := hPermutation.1
  right_inv := hPermutation.2

/-- A valid artifact explicitly exhibits a symmetric exact-real target member. -/
theorem Valid.nonempty {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hValid : certificate.Valid) :
    ∃ state, SymmetricRealMatrixInBox state certificate.data.targetBox := by
  exact ⟨certificate.data.witnessReal,
    hValid.witnessValid.real_isHermitian,
    hValid.witnessValid.real_in_targetBox⟩

/-- Every symmetric exact-real target represented by an accepted recursive
trace is positive semidefinite. -/
theorem Valid.posSemidef {n : Nat}
    {certificate : RealIntervalLDLTCertificate n}
    (hValid : certificate.Valid)
    {state : Matrix (Fin n) (Fin n) ℝ}
    (hContains : SymmetricRealMatrixInBox state certificate.data.targetBox) :
    state.PosSemidef := by
  let equivalence := certificate.permutationEquiv hValid.permutationValid
  have hPermutedHermitian :
      (state.submatrix equivalence equivalence).IsHermitian :=
    hContains.1.submatrix equivalence
  have hPermutedContains : RealMatrixInBox
      (state.submatrix equivalence equivalence) certificate.permutedTargetBox := by
    intro i j
    exact hContains.2 (equivalence i) (equivalence j)
  have hPermutedPSD :
      (state.submatrix equivalence equivalence).PosSemidef :=
    hValid.traceValid.posSemidef hPermutedHermitian hPermutedContains
  exact (Matrix.posSemidef_submatrix_equiv equivalence).mp hPermutedPSD

end RealIntervalLDLTCertificate

end Verification

end LeanPolar
