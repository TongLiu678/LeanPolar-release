module

public import LeanPolar.Mueller.IntervalBox
public import LeanPolar.Verification.ComplexIntervalLDLHChecker

/-!
# Certificates from real Mueller boxes to covariance admissibility

The serialized payload contains only real binary64 endpoint matrices and an
explicit real Mueller-coordinate witness.  The complex covariance rectangle
box is always recomputed in Lean with `muellerBoxToCoherencyBox`; an untrusted
producer cannot substitute an unrelated complex target box.

Acceptance proves the narrow predicate `MuellerMatrix.CovarianceAdmissible`
for every exact-real Mueller matrix in the original box.  It does not prove
passivity, reciprocity, a gain bound, device realizability, calibration
correctness, or floating-point execution semantics.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

/-- Identifier for the frozen Task-12 Mueller checker source manifest.
The certificate and checker files themselves are excluded to avoid a
self-reference. -/
def expectedMuellerIntervalLDLHSourceHash : String :=
  "f179b4fdb1cc97357179f054654602c438333794e02787ec9f7f6ed41c2c69ce"

/-- Exact arithmetic identity required from an untrusted producer.  Binary64
objects are decoded exactly to rationals before the covariance map and Schur
trace are checked. -/
def expectedMuellerIntervalLDLHArithmetic : String :=
  "ieee754-real-mueller-endpoints-exact-rational-map-complex-ldlh-v1"

/-- Raw real Mueller-coordinate endpoints and an explicit real witness.  No
independently supplied complex covariance box appears in this schema. -/
structure Binary64MuellerIntervalData where
  targetLowerBits : Matrix (Fin 4) (Fin 4) ℕ
  targetUpperBits : Matrix (Fin 4) (Fin 4) ℕ
  witnessBits : Matrix (Fin 4) (Fin 4) ℕ

namespace Binary64MuellerIntervalData

def targetBox (data : Binary64MuellerIntervalData) :
    RationalMatrixBox (Fin 4) :=
  fun i j =>
    ⟨binary64ToRat (data.targetLowerBits i j),
      binary64ToRat (data.targetUpperBits i j)⟩

def witness (data : Binary64MuellerIntervalData) : Matrix (Fin 4) (Fin 4) ℚ :=
  binary64MatrixToRat data.witnessBits

noncomputable def witnessReal (data : Binary64MuellerIntervalData) :
    MuellerMatrix :=
  fun i j => (data.witness i j : ℝ)

def Finite (data : Binary64MuellerIntervalData) : Prop :=
  Binary64MatrixFinite data.targetLowerBits ∧
    Binary64MatrixFinite data.targetUpperBits ∧
    Binary64MatrixFinite data.witnessBits

instance (data : Binary64MuellerIntervalData) : Decidable data.Finite := by
  unfold Finite
  infer_instance

/-- The explicit exact-rational witness lies entrywise in the original real
Mueller box.  Mueller coordinates are not required to form a symmetric
matrix. -/
def WitnessValid (data : Binary64MuellerIntervalData) : Prop :=
  ∀ i j,
    (data.targetBox i j).lower ≤ data.witness i j ∧
      data.witness i j ≤ (data.targetBox i j).upper

instance (data : Binary64MuellerIntervalData) : Decidable data.WitnessValid := by
  unfold WitnessValid
  infer_instance

theorem WitnessValid.real_in_targetBox
    {data : Binary64MuellerIntervalData}
    (hValid : data.WitnessValid) :
    MuellerMatrixInBox data.witnessReal data.targetBox := by
  intro i j
  rcases hValid i j with ⟨hLower, hUpper⟩
  constructor
  · change ((data.targetBox i j).lower : ℝ) ≤ (data.witness i j : ℝ)
    exact_mod_cast hLower
  · change (data.witness i j : ℝ) ≤ ((data.targetBox i j).upper : ℝ)
    exact_mod_cast hUpper

end Binary64MuellerIntervalData

/-- Proof-carrying covariance-admissibility certificate whose only serialized
uncertainty payload is the original real Mueller-coordinate box. -/
structure MuellerIntervalLDLHCertificate where
  sourceHash : String
  data : Binary64MuellerIntervalData
  permutation : SchurIndex 4 → Fin 4
  inversePermutation : Fin 4 → SchurIndex 4
  trace : ComplexIntervalLDLHTrace 4
  producerVersion : String
  inputArtifactHash : String
  producerArtifactHash : String
  producerArithmetic : String

namespace ComplexIntervalLDLHTrace

/-- The frozen Mueller schema-v1 wrapper admits only the original strictly
positive scalar-pivot trace shape.  Direct complex schema-v2 certificates may
use `zeroStep`, but that extension must not silently broaden this legacy
wrapper. -/
def strictPositiveStepsOnly : {n : Nat} → ComplexIntervalLDLHTrace n → Bool
  | 0, .nil => true
  | _n + 1, .step _pivot _multipliers _schurBox tail =>
      tail.strictPositiveStepsOnly
  | _n + 1, .zeroStep _pivot _tailBox _tail => false

end ComplexIntervalLDLHTrace

namespace MuellerIntervalLDLHCertificate

/-- The complex target is derived, never serialized independently. -/
def mappedBox (certificate : MuellerIntervalLDLHCertificate) :
    RationalComplexMatrixBox (Fin 4) :=
  muellerBoxToCoherencyBox certificate.data.targetBox

def permutedMappedBox (certificate : MuellerIntervalLDLHCertificate) :
    RationalComplexMatrixBox (SchurIndex 4) :=
  certificate.mappedBox.submatrix certificate.permutation certificate.permutation

def PermutationValid (certificate : MuellerIntervalLDLHCertificate) : Prop :=
  RealIntervalLDLTPermutationValid certificate.permutation
    certificate.inversePermutation

instance (certificate : MuellerIntervalLDLHCertificate) :
    Decidable certificate.PermutationValid := by
  unfold PermutationValid RealIntervalLDLTPermutationValid
  infer_instance

/-- Complete frozen schema-v1 checker relation.  Every condition is recomputed
from the raw real payload and exact rational arithmetic, and the trace is
restricted to the original strictly positive scalar-pivot constructors. -/
def Valid (certificate : MuellerIntervalLDLHCertificate) : Prop :=
  certificate.sourceHash = expectedMuellerIntervalLDLHSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.inputArtifactHash ∧
    SHA256IdentifierFormat certificate.producerArtifactHash ∧
    certificate.producerArithmetic = expectedMuellerIntervalLDLHArithmetic ∧
    certificate.data.Finite ∧
    MatrixBoxOrdered certificate.data.targetBox ∧
    certificate.data.WitnessValid ∧
    ComplexMatrixBoxOrdered certificate.mappedBox ∧
    ComplexMatrixBoxDiagonalReal certificate.mappedBox ∧
    ComplexMatrixBoxConjugateCompatible certificate.mappedBox ∧
    certificate.PermutationValid ∧
    certificate.trace.strictPositiveStepsOnly = true ∧
    certificate.trace.Valid certificate.permutedMappedBox

instance (certificate : MuellerIntervalLDLHCertificate) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.witnessValid {certificate : MuellerIntervalLDLHCertificate}
    (hValid : certificate.Valid) : certificate.data.WitnessValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, hWitness, _mappedOrdered,
    _diagonal, _compatible, _permutation, _strictTrace, _trace⟩
  exact hWitness

theorem Valid.permutationValid
    {certificate : MuellerIntervalLDLHCertificate}
    (hValid : certificate.Valid) : certificate.PermutationValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, _witness, _mappedOrdered,
    _diagonal, _compatible, hPermutation, _strictTrace, _trace⟩
  exact hPermutation

theorem Valid.traceValid {certificate : MuellerIntervalLDLHCertificate}
    (hValid : certificate.Valid) :
    certificate.trace.Valid certificate.permutedMappedBox := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _finite, _ordered, _witness, _mappedOrdered,
    _diagonal, _compatible, _permutation, _strictTrace, hTrace⟩
  exact hTrace

def permutationEquiv (certificate : MuellerIntervalLDLHCertificate)
    (hPermutation : certificate.PermutationValid) : SchurIndex 4 ≃ Fin 4 where
  toFun := certificate.permutation
  invFun := certificate.inversePermutation
  left_inv := hPermutation.1
  right_inv := hPermutation.2

/-- Acceptance is explicitly non-vacuous in the original real Mueller box. -/
theorem Valid.nonempty {certificate : MuellerIntervalLDLHCertificate}
    (hValid : certificate.Valid) :
    ∃ M, MuellerMatrixInBox M certificate.data.targetBox := by
  exact ⟨certificate.data.witnessReal,
    hValid.witnessValid.real_in_targetBox⟩

/-- Every exact-real Mueller matrix in an accepted original box has a PSD
covariance image. -/
theorem Valid.covariancePosSemidef
    {certificate : MuellerIntervalLDLHCertificate}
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

/-- Whole-original-box soundness for the deliberately narrow covariance
criterion. -/
theorem Valid.covarianceAdmissible
    {certificate : MuellerIntervalLDLHCertificate}
    (hValid : certificate.Valid)
    {M : MuellerMatrix}
    (hContains : MuellerMatrixInBox M certificate.data.targetBox) :
    M.CovarianceAdmissible := by
  exact hValid.covariancePosSemidef hContains

end MuellerIntervalLDLHCertificate

namespace MuellerIntervalLDLHCertificateChecker

def check (certificate : MuellerIntervalLDLHCertificate) : Bool :=
  decide certificate.Valid

theorem check_eq_true_iff {certificate : MuellerIntervalLDLHCertificate} :
    check certificate = true ↔ certificate.Valid := by
  simp [check]

theorem check_sound {certificate : MuellerIntervalLDLHCertificate}
    (hCheck : check certificate = true) : certificate.Valid :=
  check_eq_true_iff.mp hCheck

theorem check_nonempty {certificate : MuellerIntervalLDLHCertificate}
    (hCheck : check certificate = true) :
    ∃ M, MuellerMatrixInBox M certificate.data.targetBox :=
  (check_sound hCheck).nonempty

theorem check_covarianceAdmissible
    {certificate : MuellerIntervalLDLHCertificate}
    (hCheck : check certificate = true)
    {M : MuellerMatrix}
    (hContains : MuellerMatrixInBox M certificate.data.targetBox) :
    M.CovarianceAdmissible :=
  (check_sound hCheck).covarianceAdmissible hContains

/-- Paper-facing theorem: checker acceptance is both non-vacuous in the
original real payload and sound for every exact-real Mueller coordinate
matrix in that payload. -/
theorem check_nonempty_and_all_covarianceAdmissible
    {certificate : MuellerIntervalLDLHCertificate}
    (hCheck : check certificate = true) :
    (∃ M, MuellerMatrixInBox M certificate.data.targetBox) ∧
      ∀ M, MuellerMatrixInBox M certificate.data.targetBox →
        M.CovarianceAdmissible := by
  exact ⟨check_nonempty hCheck, fun _ hContains =>
    check_covarianceAdmissible hCheck hContains⟩

end MuellerIntervalLDLHCertificateChecker

end Verification

end LeanPolar
