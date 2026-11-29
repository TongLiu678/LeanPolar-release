module

public import LeanPolar.Verification.MuellerZeroAwareIntervalLDLHCertificate
public import LeanPolar.Verification.UnitBoxFiniteHull
public import LeanPolar.Verification.FiniteHullConeAdapters
public import LeanPolar.Verification.MuellerConeCertificateAdapters

/-!
# Zero-aware unit-box finite hull certificate for raw Mueller affine families

This module checks raw real Mueller affine families with one to three normalized
parameters.  The executable certificate retains the exact zero/one parameter
bounds, base, directions, lexicographically serialized corners, nested corner
certificates, and the hashes supplied independently to the generated replay.

The soundness theorem is a whole-family theorem.  It uses an explicit
equivalence from serialized `Fin (2 ^ p)` indices to Boolean corners, the
existing `FiniteHullCertificate` kernel, and the existing normalized-unit-box
barycentric interpolation theorem.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

/-- Exact arithmetic contract for the schema-v2 unit-box Mueller producer. -/
def expectedMuellerZeroAwareUnitBoxFiniteHullArithmetic : String :=
  "ieee754-real-mueller-affine-unit-box-exact-rational-corners-zero-aware-v2"

/-- Bit of serialized corner index `c` for parameter `i`.  Coordinate zero is
the least-significant bit, matching the frozen lexicographic serialization. -/
def cornerBit (p : Nat) (c : Fin (2 ^ p)) (i : Fin p) : Bool :=
  (c.val / (2 ^ i.val)) % 2 = 1

/-- The Boolean corner represented by one serialized corner index. -/
def serializedCorner (p : Nat) (c : Fin (2 ^ p)) :
    NormalizedUnitBox.Corner p :=
  fun i => cornerBit p c i

/-- For the frozen one-to-three-parameter method, binary serialization is a
bijection onto all Boolean corners.  This proof is kernel-reduced over the
three bounded finite cases; it is not a generated artifact axiom. -/
theorem serializedCorner_bijective {p : Nat} (hLower : 1 ≤ p) (hUpper : p ≤ 3) :
    Function.Bijective (serializedCorner p) := by
  interval_cases p <;> decide

/-- Explicit equivalence between serialized `Fin (2 ^ p)` corners and the
`Fin p → Bool` corners used by `NormalizedUnitBox`. -/
noncomputable def serializedCornerEquiv (p : Nat) (hLower : 1 ≤ p) (hUpper : p ≤ 3) :
    Fin (2 ^ p) ≃ NormalizedUnitBox.Corner p :=
  Equiv.ofBijective (serializedCorner p) (serializedCorner_bijective hLower hUpper)

@[simp] theorem serializedCornerEquiv_apply (p : Nat) (hLower : 1 ≤ p)
    (hUpper : p ≤ 3) (c : Fin (2 ^ p)) :
    serializedCornerEquiv p hLower hUpper c = serializedCorner p c := rfl

/-- Exact rational corner recomputation from base and directions. -/
def rationalCornerPoint {p : Nat}
    (base : Matrix (Fin 4) (Fin 4) ℚ)
    (directions : Fin p → Matrix (Fin 4) (Fin 4) ℚ)
    (c : Fin (2 ^ p)) : Matrix (Fin 4) (Fin 4) ℚ :=
  base + ∑ i : Fin p, if cornerBit p c i then directions i else 0

/-- Exact real corner recomputation from base and directions. -/
noncomputable def realCornerPoint {p : Nat}
    (base : MuellerMatrix)
    (directions : Fin p → MuellerMatrix)
    (c : Fin (2 ^ p)) : MuellerMatrix :=
  base + ∑ i : Fin p, if cornerBit p c i then directions i else 0

/-- Proof-carrying zero-aware finite-hull certificate over raw Mueller affine
unit-box payloads with one to three parameters. -/
structure MuellerZeroAwareUnitBoxFiniteHullCertificate (p : Nat) where
  sourceHash : String
  parameterLowerBits : Fin p → ℕ
  parameterUpperBits : Fin p → ℕ
  baseBits : Matrix (Fin 4) (Fin 4) ℕ
  directionBits : Fin p → Matrix (Fin 4) (Fin 4) ℕ
  cornerBits : Fin (2 ^ p) → Matrix (Fin 4) (Fin 4) ℕ
  cornerCertificates : Fin (2 ^ p) → MuellerZeroAwareIntervalLDLHCertificate
  cornerArtifactHashes : Fin (2 ^ p) → String
  producerVersion : String
  inputArtifactHash : String
  producerArtifactHash : String
  producerArithmetic : String

namespace MuellerZeroAwareUnitBoxFiniteHullCertificate

def baseRat {p : Nat} (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) :
    Matrix (Fin 4) (Fin 4) ℚ :=
  binary64MatrixToRat certificate.baseBits

def directionRat {p : Nat} (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p)
    (i : Fin p) : Matrix (Fin 4) (Fin 4) ℚ :=
  binary64MatrixToRat (certificate.directionBits i)

def cornerRat {p : Nat} (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p)
    (c : Fin (2 ^ p)) : Matrix (Fin 4) (Fin 4) ℚ :=
  binary64MatrixToRat (certificate.cornerBits c)

noncomputable def baseReal {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) : MuellerMatrix :=
  fun i j => (certificate.baseRat i j : ℝ)

noncomputable def directionReal {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) (k : Fin p) :
    MuellerMatrix :=
  fun i j => (certificate.directionRat k i j : ℝ)

noncomputable def cornerReal {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) (c : Fin (2 ^ p)) :
    MuellerMatrix :=
  fun i j => (certificate.cornerRat c i j : ℝ)

/-- Complete checker predicate.  The three expected hashes are supplied as
independent replay inputs, avoiding a self-referential source-closure hash. -/
def Valid {p : Nat} (expectedSourceHash expectedInputArtifactHash
    expectedProducerArtifactHash : String)
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) : Prop :=
  certificate.sourceHash = expectedSourceHash ∧
    SHA256IdentifierFormat expectedSourceHash ∧
    certificate.inputArtifactHash = expectedInputArtifactHash ∧
    SHA256IdentifierFormat expectedInputArtifactHash ∧
    certificate.producerArtifactHash = expectedProducerArtifactHash ∧
    SHA256IdentifierFormat expectedProducerArtifactHash ∧
    certificate.producerVersion ≠ "" ∧
    certificate.producerArithmetic = expectedMuellerZeroAwareUnitBoxFiniteHullArithmetic ∧
    1 ≤ p ∧ p ≤ 3 ∧
    (∀ i, certificate.parameterLowerBits i = 0) ∧
    (∀ i, certificate.parameterUpperBits i = 4607182418800017408) ∧
    Binary64MatrixFinite certificate.baseBits ∧
    (∀ i, Binary64MatrixFinite (certificate.directionBits i)) ∧
    (∀ c, Binary64MatrixFinite (certificate.cornerBits c)) ∧
    (∀ c, certificate.cornerRat c =
      rationalCornerPoint certificate.baseRat certificate.directionRat c) ∧
    (∀ c, (certificate.cornerCertificates c).Valid) ∧
    (∀ c, (certificate.cornerCertificates c).data.targetLowerBits = certificate.cornerBits c) ∧
    (∀ c, (certificate.cornerCertificates c).data.targetUpperBits = certificate.cornerBits c) ∧
    (∀ c, (certificate.cornerCertificates c).data.witnessBits = certificate.cornerBits c) ∧
    (∀ c, (certificate.cornerCertificates c).producerArtifactHash =
      certificate.cornerArtifactHashes c) ∧
    (∀ c, SHA256IdentifierFormat (certificate.cornerArtifactHashes c))

instance {p : Nat} (expectedSourceHash expectedInputArtifactHash
    expectedProducerArtifactHash : String)
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) :
    Decidable (certificate.Valid expectedSourceHash expectedInputArtifactHash
      expectedProducerArtifactHash) := by
  unfold Valid
  infer_instance

theorem Valid.parameterCountBounds {p : Nat} {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) : 1 ≤ p ∧ p ≤ 3 := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, hLower, hUpper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, _recomputed,
    _cornerValid, _lowerBound, _upperBound, _witness, _nestedHash,
    _nestedHashFormat⟩
  exact ⟨hLower, hUpper⟩

theorem Valid.cornerRecomputed {p : Nat} {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    certificate.cornerRat c =
      rationalCornerPoint certificate.baseRat certificate.directionRat c := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, _lower, _upper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, hRecomputed,
    _cornerValid, _lowerBound, _upperBound, _witness, _nestedHash,
    _nestedHashFormat⟩
  exact hRecomputed c

theorem Valid.cornerValid {p : Nat} {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    (certificate.cornerCertificates c).Valid := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, _lower, _upper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, _recomputed,
    hCornerValid, _lowerBound, _upperBound, _witness, _nestedHash,
    _nestedHashFormat⟩
  exact hCornerValid c

theorem Valid.cornerTargetLowerBits {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    (certificate.cornerCertificates c).data.targetLowerBits = certificate.cornerBits c := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, _lower, _upper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, _recomputed,
    _cornerValid, hLowerBound, _upperBound, _witness, _nestedHash,
    _nestedHashFormat⟩
  exact hLowerBound c

theorem Valid.cornerTargetUpperBits {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    (certificate.cornerCertificates c).data.targetUpperBits = certificate.cornerBits c := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, _lower, _upper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, _recomputed,
    _cornerValid, _lowerBound, hUpperBound, _witness, _nestedHash,
    _nestedHashFormat⟩
  exact hUpperBound c

theorem Valid.cornerWitnessBits {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    (certificate.cornerCertificates c).data.witnessBits = certificate.cornerBits c := by
  rcases hValid with ⟨_source, _sourceFormat, _input, _inputFormat, _artifact,
    _artifactFormat, _producer, _arithmetic, _lower, _upper, _lowerBits,
    _upperBits, _baseFinite, _directionFinite, _cornerFinite, _recomputed,
    _cornerValid, _lowerBound, _upperBound, hWitness, _nestedHash,
    _nestedHashFormat⟩
  exact hWitness c

theorem Valid.cornerCertificatePoint_eq_cornerReal {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    muellerZeroAwareIntervalLDLHCertificatePointSpec.point
        (certificate.cornerCertificates c) = certificate.cornerReal c := by
  ext i j
  have hWitness := hValid.cornerWitnessBits c
  simp [muellerZeroAwareIntervalLDLHCertificatePointSpec,
    Binary64MuellerZeroAwareIntervalData.witnessReal,
    Binary64MuellerZeroAwareIntervalData.witness, cornerReal, cornerRat,
    hWitness]

theorem Valid.cornerReal_eq_realCornerPoint {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    certificate.cornerReal c =
      realCornerPoint certificate.baseReal certificate.directionReal c := by
  ext i j
  have hRecomputedRat := congrFun (congrFun (hValid.cornerRecomputed c) i) j
  have hRecomputedReal : (certificate.cornerRat c i j : ℝ) =
      (rationalCornerPoint certificate.baseRat certificate.directionRat c i j : ℝ) :=
    congrArg (fun value : ℚ => (value : ℝ)) hRecomputedRat
  change (certificate.cornerRat c i j : ℝ) = _
  rw [hRecomputedReal]
  simp only [rationalCornerPoint, realCornerPoint, Matrix.add_apply, baseReal]
  have hSum :
      (((∑ k, if cornerBit p c k then certificate.directionRat k else 0) i j : ℚ) : ℝ) =
        (∑ k, if cornerBit p c k then certificate.directionReal k else 0) i j := by
    have hRat := Matrix.sum_apply i j Finset.univ
      (fun k => if cornerBit p c k then certificate.directionRat k else 0)
    have hReal := Matrix.sum_apply i j Finset.univ
      (fun k => if cornerBit p c k then certificate.directionReal k else 0)
    rw [hRat, hReal]
    simp only [Matrix.ite_apply, Matrix.zero_apply, directionReal]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : cornerBit p c k = true <;> simp [h]
  rw [Rat.cast_add, hSum]

theorem Valid.cornerCovarianceAdmissible {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) (c : Fin (2 ^ p)) :
    (certificate.cornerReal c).CovarianceAdmissible := by
  have hCornerValid := hValid.cornerValid c
  have hWitnessInBox : MuellerMatrixInBox (certificate.cornerReal c)
      (certificate.cornerCertificates c).data.targetBox := by
    intro i j
    have hLowEq := congrFun (congrFun (hValid.cornerTargetLowerBits c) i) j
    have hHighEq := congrFun (congrFun (hValid.cornerTargetUpperBits c) i) j
    unfold Binary64MuellerZeroAwareIntervalData.targetBox cornerReal cornerRat
    rw [hLowEq, hHighEq]
    exact ⟨le_refl _, le_refl _⟩
  exact hCornerValid.covarianceAdmissible hWitnessInBox

/-- The actual nested corner certificates form a nonempty finite-hull
certificate. -/
def finiteHullCertificate {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) :
    FiniteHullCertificate MuellerZeroAwareIntervalLDLHCertificate where
  vertices := List.ofFn certificate.cornerCertificates

@[simp] theorem finiteHullCertificate_vertices_length {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) :
    certificate.finiteHullCertificate.vertices.length = 2 ^ p := by
  simp [finiteHullCertificate]

theorem Valid.finiteHullCertificateValid {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) :
    certificate.finiteHullCertificate.Valid
      muellerZeroAwareIntervalLDLHConeCertificateDecision := by
  constructor
  · simp [finiteHullCertificate]
  · rw [List.forall_iff_forall_mem]
    intro vertex hVertex
    rcases List.mem_ofFn.mp hVertex with ⟨c, rfl⟩
    exact hValid.cornerValid c

/-- Reindex the serialized certificate list by the exact Boolean corners used
by the normalized-unit-box barycentric theorem. -/
noncomputable def finiteHullIndexEquiv {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p)
    (hLower : 1 ≤ p) (hUpper : p ≤ 3) :
    Fin certificate.finiteHullCertificate.vertices.length ≃
      NormalizedUnitBox.Corner p :=
  (finCongr (finiteHullCertificate_vertices_length certificate)).trans
    (serializedCornerEquiv p hLower hUpper)

/-- Barycentric coordinates over the actual serialized nested certificates. -/
noncomputable def finiteHullCoordinates {p : Nat}
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p)
    (hLower : 1 ≤ p) (hUpper : p ≤ 3)
    (parameter : NormalizedUnitBox.Parameter p) :
    FiniteBarycentricCoordinates MuellerZeroAwareIntervalLDLHCertificate
      certificate.finiteHullCertificate where
  vertices_nonempty := by simp [finiteHullCertificate]
  weight := fun index =>
    NormalizedUnitBox.weight parameter
      (certificate.finiteHullIndexEquiv hLower hUpper index)
  weight_nonnegative := fun index =>
    NormalizedUnitBox.weight_nonnegative parameter
      (certificate.finiteHullIndexEquiv hLower hUpper index)
  weight_sum_eq_one := by
    calc
      (∑ index, NormalizedUnitBox.weight parameter
          (certificate.finiteHullIndexEquiv hLower hUpper index)) =
          ∑ corner : NormalizedUnitBox.Corner p,
            NormalizedUnitBox.weight parameter corner := by
        exact Equiv.sum_comp (certificate.finiteHullIndexEquiv hLower hUpper)
          (NormalizedUnitBox.weight parameter)
      _ = 1 := NormalizedUnitBox.weight_sum_eq_one parameter

theorem Valid.finiteHullPoint_eq_affine {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash)
    (parameter : NormalizedUnitBox.Parameter p) :
    (certificate.finiteHullCoordinates hValid.parameterCountBounds.1
      hValid.parameterCountBounds.2 parameter).point
        muellerZeroAwareIntervalLDLHCertificatePointSpec =
      certificate.baseReal +
        ∑ i, (parameter i : ℝ) • certificate.directionReal i := by
  let hLower := hValid.parameterCountBounds.1
  let hUpper := hValid.parameterCountBounds.2
  let indexEquiv := certificate.finiteHullIndexEquiv hLower hUpper
  change (∑ index, NormalizedUnitBox.weight parameter (indexEquiv index) •
      muellerZeroAwareIntervalLDLHCertificatePointSpec.point
        (certificate.finiteHullCertificate.vertices.get index)) = _
  calc
    (∑ index, NormalizedUnitBox.weight parameter (indexEquiv index) •
        muellerZeroAwareIntervalLDLHCertificatePointSpec.point
          (certificate.finiteHullCertificate.vertices.get index)) =
        ∑ index, NormalizedUnitBox.weight parameter (indexEquiv index) •
          NormalizedUnitBox.cornerPoint certificate.baseReal
            certificate.directionReal (indexEquiv index) := by
      apply Finset.sum_congr rfl
      intro index _
      let serializedIndex : Fin (2 ^ p) :=
        (finCongr (finiteHullCertificate_vertices_length certificate)) index
      have hGet : certificate.finiteHullCertificate.vertices.get index =
          certificate.cornerCertificates serializedIndex := by
        simp only [finiteHullCertificate, List.get_ofFn]
        apply congrArg certificate.cornerCertificates
        apply Fin.ext
        rfl
      rw [hGet, hValid.cornerCertificatePoint_eq_cornerReal serializedIndex,
        hValid.cornerReal_eq_realCornerPoint serializedIndex]
      rfl
    _ = ∑ corner : NormalizedUnitBox.Corner p,
          NormalizedUnitBox.weight parameter corner •
            NormalizedUnitBox.cornerPoint certificate.baseReal
              certificate.directionReal corner := by
      exact Equiv.sum_comp indexEquiv (fun corner =>
        NormalizedUnitBox.weight parameter corner •
          NormalizedUnitBox.cornerPoint certificate.baseReal
            certificate.directionReal corner)
    _ = certificate.baseReal +
          ∑ i, (parameter i : ℝ) • certificate.directionReal i :=
      NormalizedUnitBox.weightedCornerPoint_eq_affine
        certificate.baseReal certificate.directionReal parameter

/-- Whole-family theorem: validity certifies covariance admissibility of every
affine family member for every parameter in the normalized unit box. -/
theorem Valid.all_affine_family_covarianceAdmissible {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hValid : certificate.Valid sourceHash inputHash artifactHash) :
    ∀ parameter : NormalizedUnitBox.Parameter p,
      (certificate.baseReal +
        ∑ i, (parameter i : ℝ) • certificate.directionReal i).CovarianceAdmissible := by
  intro parameter
  rw [← mem_muellerCovarianceAdmissibleCone]
  have hInCone :=
    (certificate.finiteHullCoordinates hValid.parameterCountBounds.1
      hValid.parameterCountBounds.2 parameter).point_mem_cone
        muellerZeroAwareIntervalLDLHCertificatePointSpec
        hValid.finiteHullCertificateValid
  rw [hValid.finiteHullPoint_eq_affine parameter] at hInCone
  exact hInCone

end MuellerZeroAwareUnitBoxFiniteHullCertificate

namespace MuellerZeroAwareUnitBoxFiniteHullCertificateChecker

def check {p : Nat} (expectedSourceHash expectedInputArtifactHash
    expectedProducerArtifactHash : String)
    (certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p) : Bool :=
  decide (certificate.Valid expectedSourceHash expectedInputArtifactHash
    expectedProducerArtifactHash)

theorem check_eq_true_iff {p : Nat} {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p} :
    check sourceHash inputHash artifactHash certificate = true ↔
      certificate.Valid sourceHash inputHash artifactHash := by
  simp [check]

theorem check_sound {p : Nat} {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hCheck : check sourceHash inputHash artifactHash certificate = true) :
    certificate.Valid sourceHash inputHash artifactHash :=
  check_eq_true_iff.mp hCheck

theorem check_all_corners_covarianceAdmissible {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hCheck : check sourceHash inputHash artifactHash certificate = true)
    (c : Fin (2 ^ p)) : (certificate.cornerReal c).CovarianceAdmissible :=
  (check_sound hCheck).cornerCovarianceAdmissible c

/-- Replay-facing quantified theorem.  This is the acceptance claim generated
for every candidate, rather than a corner-only theorem. -/
theorem check_all_affine_family_covarianceAdmissible {p : Nat}
    {sourceHash inputHash artifactHash : String}
    {certificate : MuellerZeroAwareUnitBoxFiniteHullCertificate p}
    (hCheck : check sourceHash inputHash artifactHash certificate = true) :
    ∀ parameter : NormalizedUnitBox.Parameter p,
      (certificate.baseReal +
        ∑ i, (parameter i : ℝ) • certificate.directionReal i).CovarianceAdmissible :=
  (check_sound hCheck).all_affine_family_covarianceAdmissible

end MuellerZeroAwareUnitBoxFiniteHullCertificateChecker

end Verification

end LeanPolar
