module

public import LeanPolar.Mueller.IntervalBox
public import LeanPolar.Verification.ComplexIntervalLDLHChecker

/-!
# Zero-aware certificates from real Mueller boxes to covariance admissibility

Schema version two retains the Task-12 raw real `4 x 4` Mueller payload and
recomputes the complex covariance rectangle in Lean.  Unlike the frozen
schema-v1 wrapper, this checker accepts either a strictly positive scalar pivot
or an exact-zero direct summand in the shared complex interval `LDLᴴ` trace.

Acceptance proves `MuellerMatrix.CovarianceAdmissible` for every exact-real
Mueller matrix in the original box.  It does not prove passivity, reciprocity,
device realizability, calibration correctness, or floating-point execution
semantics.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

/-- Identifier for the frozen Mueller zero-aware checker source manifest.
The certificate and checker files themselves are excluded to avoid a
self-reference. -/
def expectedMuellerZeroAwareIntervalLDLHSourceHash : String :=
  "f179b4fdb1cc97357179f054654602c438333794e02787ec9f7f6ed41c2c69ce"

/-- Exact arithmetic contract for the schema-v2 Mueller producer. -/
def expectedMuellerZeroAwareIntervalLDLHArithmetic : String :=
  "ieee754-real-mueller-endpoints-exact-rational-map-complex-ldlh-zero-aware-v2"

/-- Raw real Mueller-coordinate endpoints and an explicit real witness.  No
independently supplied complex covariance box appears in this schema. -/
structure Binary64MuellerZeroAwareIntervalData where
  targetLowerBits : Matrix (Fin 4) (Fin 4) ℕ
  targetUpperBits : Matrix (Fin 4) (Fin 4) ℕ
  witnessBits : Matrix (Fin 4) (Fin 4) ℕ

namespace Binary64MuellerZeroAwareIntervalData

def targetBox (data : Binary64MuellerZeroAwareIntervalData) :
    RationalMatrixBox (Fin 4) :=
  fun i j =>
    ⟨binary64ToRat (data.targetLowerBits i j),
      binary64ToRat (data.targetUpperBits i j)⟩

def witness (data : Binary64MuellerZeroAwareIntervalData) : Matrix (Fin 4) (Fin 4) ℚ :=
  binary64MatrixToRat data.witnessBits

noncomputable def witnessReal (data : Binary64MuellerZeroAwareIntervalData) :
    MuellerMatrix :=
  fun i j => (data.witness i j : ℝ)

def Finite (data : Binary64MuellerZeroAwareIntervalData) : Prop :=
  Binary64MatrixFinite data.targetLowerBits ∧
    Binary64MatrixFinite data.targetUpperBits ∧
    Binary64MatrixFinite data.witnessBits

instance (data : Binary64MuellerZeroAwareIntervalData) :
    Decidable data.Finite := by
  unfold Finite
  infer_instance

def WitnessValid (data : Binary64MuellerZeroAwareIntervalData) : Prop :=
  ∀ i j,
    (data.targetBox i j).lower ≤ data.witness i j ∧
      data.witness i j ≤ (data.targetBox i j).upper

instance (data : Binary64MuellerZeroAwareIntervalData) :
    Decidable data.WitnessValid := by
  unfold WitnessValid
  infer_instance

theorem WitnessValid.real_in_targetBox
    {data : Binary64MuellerZeroAwareIntervalData}
    (hValid : data.WitnessValid) :
    MuellerMatrixInBox data.witnessReal data.targetBox := by
  intro i j
  rcases hValid i j with ⟨hLower, hUpper⟩
  constructor
  · change ((data.targetBox i j).lower : ℝ) ≤ (data.witness i j : ℝ)
    exact_mod_cast hLower
  · change (data.witness i j : ℝ) ≤ ((data.targetBox i j).upper : ℝ)
    exact_mod_cast hUpper

end Binary64MuellerZeroAwareIntervalData

/-- Proof-carrying zero-aware covariance-admissibility certificate whose only
serialized uncertainty payload is the original real Mueller-coordinate box. -/
structure MuellerZeroAwareIntervalLDLHCertificate where
  sourceHash : String
  data : Binary64MuellerZeroAwareIntervalData
  permutation : SchurIndex 4 → Fin 4
  inversePermutation : Fin 4 → SchurIndex 4
  trace : ComplexIntervalLDLHTrace 4
  producerVersion : String
  inputArtifactHash : String
  producerArtifactHash : String
  producerArithmetic : String

namespace MuellerZeroAwareIntervalLDLHCertificate

def mappedBox (certificate : MuellerZeroAwareIntervalLDLHCertificate) :
    RationalComplexMatrixBox (Fin 4) :=
  muellerBoxToCoherencyBox certificate.data.targetBox

def permutedMappedBox (certificate : MuellerZeroAwareIntervalLDLHCertificate) :
    RationalComplexMatrixBox (SchurIndex 4) :=
  certificate.mappedBox.submatrix certificate.permutation certificate.permutation

def PermutationValid (certificate : MuellerZeroAwareIntervalLDLHCertificate) :
    Prop :=
  RealIntervalLDLTPermutationValid certificate.permutation
    certificate.inversePermutation

instance (certificate : MuellerZeroAwareIntervalLDLHCertificate) :
    Decidable certificate.PermutationValid := by
  unfold PermutationValid RealIntervalLDLTPermutationValid
  infer_instance

/-- Complete schema-v2 checker relation.  Every condition is recomputed from
the raw real payload and exact rational arithmetic.  Unlike schema v1, the
trace may use either `step` or `zeroStep`. -/
def Valid (certificate : MuellerZeroAwareIntervalLDLHCertificate) : Prop :=
  certificate.sourceHash = expectedMuellerZeroAwareIntervalLDLHSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.inputArtifactHash ∧
    SHA256IdentifierFormat certificate.producerArtifactHash ∧
    certificate.producerArithmetic = expectedMuellerZeroAwareIntervalLDLHArithmetic ∧
    certificate.data.Finite ∧
    MatrixBoxOrdered certificate.data.targetBox ∧
    certificate.data.WitnessValid ∧
    ComplexMatrixBoxOrdered certificate.mappedBox ∧
    ComplexMatrixBoxDiagonalReal certificate.mappedBox ∧
    ComplexMatrixBoxConjugateCompatible certificate.mappedBox ∧
    certificate.PermutationValid ∧
    certificate.trace.Valid certificate.permutedMappedBox

instance (certificate : MuellerZeroAwareIntervalLDLHCertificate) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.witnessValid
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid) : certificate.data.WitnessValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, hWitness, _mappedOrdered,
    _diagonal, _compatible, _permutation, _trace⟩
  exact hWitness

theorem Valid.permutationValid
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid) : certificate.PermutationValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, _witness, _mappedOrdered,
    _diagonal, _compatible, hPermutation, _trace⟩
  exact hPermutation

theorem Valid.traceValid {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid) :
    certificate.trace.Valid certificate.permutedMappedBox := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, _witness, _mappedOrdered,
    _diagonal, _compatible, _permutation, hTrace⟩
  exact hTrace

def permutationEquiv (certificate : MuellerZeroAwareIntervalLDLHCertificate)
    (hPermutation : certificate.PermutationValid) : SchurIndex 4 ≃ Fin 4 where
  toFun := certificate.permutation
  invFun := certificate.inversePermutation
  left_inv := hPermutation.1
  right_inv := hPermutation.2

theorem Valid.nonempty {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid) :
    ∃ M, MuellerMatrixInBox M certificate.data.targetBox := by
  exact ⟨certificate.data.witnessReal,
    hValid.witnessValid.real_in_targetBox⟩

theorem Valid.covariancePosSemidef
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid)
    {M : MuellerMatrix}
    (hContains : MuellerMatrixInBox M certificate.data.targetBox) :
    (muellerToCoherency M).PosSemidef := by
  let equivalence := certificate.permutationEquiv hValid.permutationValid
  have hMapped : HermitianComplexMatrixInBox (muellerToCoherency M)
      certificate.mappedBox :=
    muellerToCoherency_hermitian_mem_mappedBox hContains
  have hPermutedHermitian :
      ((muellerToCoherency M).submatrix equivalence equivalence).IsHermitian :=
    hMapped.1.submatrix equivalence
  have hPermutedContains : ComplexMatrixInBox
      ((muellerToCoherency M).submatrix equivalence equivalence)
      certificate.permutedMappedBox := by
    intro i j
    exact hMapped.2 (equivalence i) (equivalence j)
  have hPermutedPSD :
      ((muellerToCoherency M).submatrix equivalence equivalence).PosSemidef :=
    hValid.traceValid.posSemidef hPermutedHermitian hPermutedContains
  exact (Matrix.posSemidef_submatrix_equiv equivalence).mp hPermutedPSD

theorem Valid.covarianceAdmissible
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hValid : certificate.Valid)
    {M : MuellerMatrix}
    (hContains : MuellerMatrixInBox M certificate.data.targetBox) :
    M.CovarianceAdmissible := by
  exact hValid.covariancePosSemidef hContains

end MuellerZeroAwareIntervalLDLHCertificate

namespace MuellerZeroAwareIntervalLDLHCertificateChecker

def check (certificate : MuellerZeroAwareIntervalLDLHCertificate) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {certificate : MuellerZeroAwareIntervalLDLHCertificate} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_nonempty {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hCheck : check certificate = true) :
    ∃ M, MuellerMatrixInBox M certificate.data.targetBox :=
  (check_sound hCheck).nonempty

theorem check_covarianceAdmissible
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hCheck : check certificate = true)
    {M : MuellerMatrix}
    (hContains : MuellerMatrixInBox M certificate.data.targetBox) :
    M.CovarianceAdmissible :=
  (check_sound hCheck).covarianceAdmissible hContains

theorem check_nonempty_and_all_covarianceAdmissible
    {certificate : MuellerZeroAwareIntervalLDLHCertificate}
    (hCheck : check certificate = true) :
    (∃ M, MuellerMatrixInBox M certificate.data.targetBox) ∧
      ∀ M, MuellerMatrixInBox M certificate.data.targetBox →
        M.CovarianceAdmissible := by
  exact ⟨check_nonempty hCheck, fun _ hContains =>
    check_covarianceAdmissible hCheck hContains⟩

end MuellerZeroAwareIntervalLDLHCertificateChecker

end Verification

end LeanPolar
