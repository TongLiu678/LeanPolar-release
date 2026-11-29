module

public import LeanPolar.Verification.ComplexIntervalLDLH
public import LeanPolar.Verification.RealIntervalLDLTCertificate

/-! # Serializable certificates for complex interval `LDLᴴ` traces -/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

def expectedComplexIntervalLDLHSourceHash : String :=
  "820e00640c50ce8a0ac9216caa5e10207b0ff8914e856d6ba463cb7a1b5adf7c"

def expectedComplexIntervalLDLHArithmetic : String :=
  "ieee754-complex-rectangles-exact-rational-recursive-schur-v2"

/-- Raw finite binary64 endpoints and an explicit finite binary64 Hermitian
witness.  Binary64 objects are decoded exactly to rationals; no floating-point
operation semantics is asserted. -/
structure Binary64ComplexIntervalLDLHData (n : Nat) where
  targetReLowerBits : Matrix (Fin n) (Fin n) ℕ
  targetReUpperBits : Matrix (Fin n) (Fin n) ℕ
  targetImLowerBits : Matrix (Fin n) (Fin n) ℕ
  targetImUpperBits : Matrix (Fin n) (Fin n) ℕ
  witnessReBits : Matrix (Fin n) (Fin n) ℕ
  witnessImBits : Matrix (Fin n) (Fin n) ℕ

namespace Binary64ComplexIntervalLDLHData

def targetBox {n : Nat} (data : Binary64ComplexIntervalLDLHData n) :
    RationalComplexMatrixBox (Fin n) :=
  fun i j =>
    ⟨⟨binary64ToRat (data.targetReLowerBits i j),
        binary64ToRat (data.targetReUpperBits i j)⟩,
      ⟨binary64ToRat (data.targetImLowerBits i j),
        binary64ToRat (data.targetImUpperBits i j)⟩⟩

def witnessRe {n : Nat} (data : Binary64ComplexIntervalLDLHData n) :
    Matrix (Fin n) (Fin n) ℚ :=
  binary64MatrixToRat data.witnessReBits

def witnessIm {n : Nat} (data : Binary64ComplexIntervalLDLHData n) :
    Matrix (Fin n) (Fin n) ℚ :=
  binary64MatrixToRat data.witnessImBits

def Finite {n : Nat} (data : Binary64ComplexIntervalLDLHData n) : Prop :=
  Binary64MatrixFinite data.targetReLowerBits ∧
    Binary64MatrixFinite data.targetReUpperBits ∧
    Binary64MatrixFinite data.targetImLowerBits ∧
    Binary64MatrixFinite data.targetImUpperBits ∧
    Binary64MatrixFinite data.witnessReBits ∧
    Binary64MatrixFinite data.witnessImBits

instance {n : Nat} (data : Binary64ComplexIntervalLDLHData n) :
    Decidable data.Finite := by
  unfold Finite
  infer_instance

/-- The explicit exact-rational witness is Hermitian and lies componentwise in
the target complex rectangle box. -/
def WitnessValid {n : Nat} (data : Binary64ComplexIntervalLDLHData n) : Prop :=
  (∀ i j, data.witnessRe i j = data.witnessRe j i) ∧
    (∀ i j, data.witnessIm i j = -data.witnessIm j i) ∧
    (∀ i j,
      (data.targetBox i j).re.lower ≤ data.witnessRe i j ∧
      data.witnessRe i j ≤ (data.targetBox i j).re.upper ∧
      (data.targetBox i j).im.lower ≤ data.witnessIm i j ∧
      data.witnessIm i j ≤ (data.targetBox i j).im.upper)

instance {n : Nat} (data : Binary64ComplexIntervalLDLHData n) :
    Decidable data.WitnessValid := by
  unfold WitnessValid
  infer_instance

noncomputable def witnessComplex {n : Nat}
    (data : Binary64ComplexIntervalLDLHData n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ⟨(data.witnessRe i j : ℝ), (data.witnessIm i j : ℝ)⟩

theorem WitnessValid.complex_isHermitian {n : Nat}
    {data : Binary64ComplexIntervalLDLHData n}
    (hValid : data.WitnessValid) : data.witnessComplex.IsHermitian := by
  rw [Matrix.IsHermitian.ext_iff]
  intro i j
  apply Complex.ext
  · simp only [witnessComplex]
    rw [← starRingEnd_apply, Complex.conj_re]
    change (data.witnessRe j i : ℝ) = (data.witnessRe i j : ℝ)
    exact_mod_cast (hValid.1 i j).symm
  · simp only [witnessComplex]
    rw [← starRingEnd_apply, Complex.conj_im]
    change -(data.witnessIm j i : ℝ) = (data.witnessIm i j : ℝ)
    exact_mod_cast (hValid.2.1 i j).symm

theorem WitnessValid.complex_in_targetBox {n : Nat}
    {data : Binary64ComplexIntervalLDLHData n}
    (hValid : data.WitnessValid) :
    ComplexMatrixInBox data.witnessComplex data.targetBox := by
  intro i j
  rcases hValid.2.2 i j with ⟨hReLower, hReUpper, hImLower, hImUpper⟩
  constructor
  · constructor
    · change ((data.targetBox i j).re.lower : ℝ) ≤
        (data.witnessRe i j : ℝ)
      exact_mod_cast hReLower
    · change (data.witnessRe i j : ℝ) ≤
        ((data.targetBox i j).re.upper : ℝ)
      exact_mod_cast hReUpper
  · constructor
    · change ((data.targetBox i j).im.lower : ℝ) ≤
        (data.witnessIm i j : ℝ)
      exact_mod_cast hImLower
    · change (data.witnessIm i j : ℝ) ≤
        ((data.targetBox i j).im.upper : ℝ)
      exact_mod_cast hImUpper

end Binary64ComplexIntervalLDLHData

/-- Complete proof-carrying complex interval artifact. -/
structure ComplexIntervalLDLHCertificate (n : Nat) where
  sourceHash : String
  data : Binary64ComplexIntervalLDLHData n
  permutation : SchurIndex n → Fin n
  inversePermutation : Fin n → SchurIndex n
  trace : ComplexIntervalLDLHTrace n
  producerVersion : String
  inputArtifactHash : String
  producerArtifactHash : String
  producerArithmetic : String

namespace ComplexIntervalLDLHCertificate

def permutedTargetBox {n : Nat} (certificate : ComplexIntervalLDLHCertificate n) :
    RationalComplexMatrixBox (SchurIndex n) :=
  certificate.data.targetBox.submatrix certificate.permutation certificate.permutation

def PermutationValid {n : Nat}
    (certificate : ComplexIntervalLDLHCertificate n) : Prop :=
  RealIntervalLDLTPermutationValid certificate.permutation
    certificate.inversePermutation

instance {n : Nat} (certificate : ComplexIntervalLDLHCertificate n) :
    Decidable certificate.PermutationValid := by
  unfold PermutationValid RealIntervalLDLTPermutationValid
  infer_instance

def Valid {n : Nat} (certificate : ComplexIntervalLDLHCertificate n) : Prop :=
  certificate.sourceHash = expectedComplexIntervalLDLHSourceHash ∧
    certificate.producerVersion ≠ "" ∧
    SHA256IdentifierFormat certificate.inputArtifactHash ∧
    SHA256IdentifierFormat certificate.producerArtifactHash ∧
    certificate.producerArithmetic = expectedComplexIntervalLDLHArithmetic ∧
    0 < n ∧
    certificate.data.Finite ∧
    ComplexMatrixBoxOrdered certificate.data.targetBox ∧
    ComplexMatrixBoxDiagonalReal certificate.data.targetBox ∧
    ComplexMatrixBoxConjugateCompatible certificate.data.targetBox ∧
    certificate.data.WitnessValid ∧
    certificate.PermutationValid ∧
    certificate.trace.Valid certificate.permutedTargetBox

instance {n : Nat} (certificate : ComplexIntervalLDLHCertificate n) :
    Decidable certificate.Valid := by
  unfold Valid
  infer_instance

theorem Valid.witnessValid {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hValid : certificate.Valid) : certificate.data.WitnessValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _diagonal, _compatible,
    hWitness, _permutation, _trace⟩
  exact hWitness

theorem Valid.permutationValid {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hValid : certificate.Valid) : certificate.PermutationValid := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _diagonal, _compatible,
    _witness, hPermutation, _trace⟩
  exact hPermutation

theorem Valid.traceValid {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hValid : certificate.Valid) :
    certificate.trace.Valid certificate.permutedTargetBox := by
  rcases hValid with ⟨_source, _producer, _inputHash, _producerHash,
    _arithmetic, _dimension, _finite, _ordered, _diagonal, _compatible,
    _witness, _permutation, hTrace⟩
  exact hTrace

def permutationEquiv {n : Nat} (certificate : ComplexIntervalLDLHCertificate n)
    (hPermutation : certificate.PermutationValid) : SchurIndex n ≃ Fin n where
  toFun := certificate.permutation
  invFun := certificate.inversePermutation
  left_inv := hPermutation.1
  right_inv := hPermutation.2

/-- Every valid artifact carries an explicit exact Hermitian member. -/
theorem Valid.nonempty {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hValid : certificate.Valid) :
    ∃ state, HermitianComplexMatrixInBox state certificate.data.targetBox := by
  exact ⟨certificate.data.witnessComplex,
    hValid.witnessValid.complex_isHermitian,
    hValid.witnessValid.complex_in_targetBox⟩

/-- Whole-box soundness transported back through the checked permutation. -/
theorem Valid.posSemidef {n : Nat}
    {certificate : ComplexIntervalLDLHCertificate n}
    (hValid : certificate.Valid)
    {state : Matrix (Fin n) (Fin n) ℂ}
    (hContains : HermitianComplexMatrixInBox state certificate.data.targetBox) :
    state.PosSemidef := by
  let equivalence := certificate.permutationEquiv hValid.permutationValid
  have hPermutedHermitian :
      (state.submatrix equivalence equivalence).IsHermitian :=
    hContains.1.submatrix equivalence
  have hPermutedContains : ComplexMatrixInBox
      (state.submatrix equivalence equivalence) certificate.permutedTargetBox := by
    intro i j
    exact hContains.2 (equivalence i) (equivalence j)
  have hPermutedPSD :
      (state.submatrix equivalence equivalence).PosSemidef :=
    hValid.traceValid.posSemidef hPermutedHermitian hPermutedContains
  exact (Matrix.posSemidef_submatrix_equiv equivalence).mp hPermutedPSD

end ComplexIntervalLDLHCertificate

end Verification

end LeanPolar
