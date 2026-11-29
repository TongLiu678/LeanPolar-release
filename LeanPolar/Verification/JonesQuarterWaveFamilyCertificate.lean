module

public import LeanPolar.Jones.QuarterWavePlate
public import LeanPolar.Jones.StandardDevices
public import LeanPolar.Verification.FiniteBarycentricFamily
public import LeanPolar.Verification.FiniteHullConeAdapters
public import LeanPolar.Verification.MuellerZeroAwareIntervalLDLHCertificate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jones-origin finite-family covariance certificate

Two exact Jones quarter-wave devices are mapped to their induced Mueller
matrices and then bound to exact binary64-encoded in-Lean point certificates
checked by the zero-aware interval LDLH path. Their nonempty finite convex hull
is interpreted as an unresolved randomized/incoherent ensemble, or as a convex uncertainty
envelope over the two deterministic endpoints.

The hull is not claimed to be the image of a continuously varying Jones
parameter: the map from Jones matrices to Mueller matrices is quadratic, and
interior hull points need not be deterministic Jones matrices. All results are
exact-real and synthetic. Covariance admissibility remains the repository's
narrow PSD predicate and is not complete Mueller physicality.
Certificate hash fields are format-checked identifiers; this module does not
bind external artifact bytes.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace JonesQuarterWaveFamilyCertificate

/-- Explicit zero-aware LDLH trace recomputed from an exact rational box.
This is untrusted certificate-producing convenience; `Valid` independently
rechecks every trace field. No uniqueness or external-producer claim is made. -/
def canonicalZeroAwareTrace : (n : Nat) →
    RationalComplexMatrixBox (SchurIndex n) → ComplexIntervalLDLHTrace n
  | 0, _box => .nil
  | n + 1, box =>
      let pivot := (box (Sum.inl ()) (Sum.inl ())).re
      if pivot.lower = 0 ∧ pivot.upper = 0 then
        let tailBox : RationalComplexMatrixBox (SchurIndex n) :=
          fun i j => box (Sum.inr i) (Sum.inr j)
        .zeroStep pivot tailBox (canonicalZeroAwareTrace n tailBox)
      else
        let multipliers : SchurIndex n → RationalComplexInterval :=
          fun i => (box (Sum.inr i) (Sum.inl ())).divPositive pivot
        let schurBox : RationalComplexMatrixBox (SchurIndex n) :=
          fun i j =>
            (box (Sum.inr i) (Sum.inr j)).sub
              (complexSchurCorrection pivot multipliers i j)
        .step pivot multipliers schurBox
          (canonicalZeroAwareTrace n schurBox)

/-! Exact binary64 endpoint payloads. -/

def zeroBits : ℕ := 0
def oneBits : ℕ := 4607182418800017408
def negativeOneBits : ℕ := 13830554455654793216

/-- Exact Mueller coordinates for the two opposite quarter-wave endpoints. -/
def endpointBits (plus : Bool) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) then oneBits
    else if i.val = 2 ∧ j.val = 3 then
      if plus then negativeOneBits else oneBits
    else if i.val = 3 ∧ j.val = 2 then
      if plus then oneBits else negativeOneBits
    else zeroBits

def endpointData (plus : Bool) : Binary64MuellerZeroAwareIntervalData where
  targetLowerBits := endpointBits plus
  targetUpperBits := endpointBits plus
  witnessBits := endpointBits plus

/-- Exact in-Lean point certificate whose trace is regenerated from its raw Mueller
payload. -/
def endpointCertificate (plus : Bool) :
    MuellerZeroAwareIntervalLDLHCertificate :=
  let data := endpointData plus
  let mapped := muellerBoxToCoherencyBox data.targetBox
  let permuted := mapped.submatrix schurIndexRank schurIndexRank
  {
    sourceHash := expectedMuellerZeroAwareIntervalLDLHSourceHash
    data := data
    permutation := schurIndexRank
    inversePermutation := finToSchurIndex
    trace := canonicalZeroAwareTrace 4 permuted
    producerVersion := "lean-jones-quarter-wave-family-v1"
    inputArtifactHash :=
      "1111111111111111111111111111111111111111111111111111111111111111"
    producerArtifactHash :=
      "2222222222222222222222222222222222222222222222222222222222222222"
    producerArithmetic := expectedMuellerZeroAwareIntervalLDLHArithmetic
  }

def plusCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  endpointCertificate true

def minusCertificate : MuellerZeroAwareIntervalLDLHCertificate :=
  endpointCertificate false

/-- The decoded positive endpoint is exactly its convention-fixed explicit
Mueller matrix. -/
theorem plus_witness_eq_mueller :
    plusCertificate.data.witnessReal = JonesMat.quarterWavePlusMueller := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [plusCertificate, endpointCertificate, endpointData,
      Binary64MuellerZeroAwareIntervalData.witnessReal,
      Binary64MuellerZeroAwareIntervalData.witness, binary64MatrixToRat,
      endpointBits, zeroBits, oneBits, negativeOneBits,
      binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus, JonesMat.quarterWavePlusMueller]

/-- The decoded negative endpoint is exactly its convention-fixed explicit
Mueller matrix. -/
theorem minus_witness_eq_mueller :
    minusCertificate.data.witnessReal = JonesMat.quarterWaveMinusMueller := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [minusCertificate, endpointCertificate, endpointData,
      Binary64MuellerZeroAwareIntervalData.witnessReal,
      Binary64MuellerZeroAwareIntervalData.witness, binary64MatrixToRat,
      endpointBits, zeroBits, oneBits, negativeOneBits,
      binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus, JonesMat.quarterWaveMinusMueller]

/-- The binary64-encoded positive endpoint is bound to a deterministic Jones
origin, not merely to an unrelated covariance-admissible fixture. -/
theorem plus_witness_eq_inducedMueller :
    plusCertificate.data.witnessReal =
      inducedMueller JonesMat.quarterWavePlus := by
  rw [plus_witness_eq_mueller]
  exact JonesMat.inducedMueller_quarterWavePlus.symm

/-- The binary64-encoded negative endpoint is bound to a deterministic Jones
origin, not merely to an unrelated covariance-admissible fixture. -/
theorem minus_witness_eq_inducedMueller :
    minusCertificate.data.witnessReal =
      inducedMueller JonesMat.quarterWaveMinus := by
  rw [minus_witness_eq_mueller]
  exact JonesMat.inducedMueller_quarterWaveMinus.symm

/-- The two Jones-origin point certificates form one nonempty
finite-family certificate. -/
def familyCertificate :
    FiniteHullCertificate MuellerZeroAwareIntervalLDLHCertificate :=
  ⟨[plusCertificate, minusCertificate]⟩

/-- A checker-accepted family certificate denotes a nonempty convex hull
wholly contained in the covariance-admissibility cone. -/
theorem family_nonempty_and_covarianceAdmissible_of_check
    (hCheck :
      FiniteHullCertificateChecker.check
        muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
          true) :
    (convexHull ℝ
      (familyCertificate.vertexSet
        muellerZeroAwareIntervalLDLHCertificatePointSpec)).Nonempty ∧
      convexHull ℝ
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec) ⊆
        muellerCovarianceAdmissibleCone :=
  FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone
    muellerZeroAwareIntervalLDLHCertificatePointSpec hCheck

/-- Closed unit interval used for the convex two-endpoint family. -/
def MixingParameter := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

def plusParameter : MixingParameter := ⟨1, by norm_num⟩
def minusParameter : MixingParameter := ⟨0, by norm_num⟩

def familyWeights (t : MixingParameter) :
    Fin familyCertificate.vertices.length → ℝ :=
  fun index => if index.val = 0 then t.1 else 1 - t.1

def familyCoordinates (t : MixingParameter) :
    FiniteBarycentricCoordinates MuellerZeroAwareIntervalLDLHCertificate
      familyCertificate where
  vertices_nonempty := by decide
  weight := familyWeights t
  weight_nonnegative := by
    intro index
    fin_cases index
    · exact t.2.1
    · exact sub_nonneg.mpr t.2.2
  weight_sum_eq_one := by
    rw [Finset.sum_fin_eq_sum_range]
    norm_num [familyWeights, familyCertificate, Finset.sum_range_succ]

/-- Parameterized convex family over the two in-Lean Jones-origin
vertices. -/
def family :
    FiniteBarycentricFamily MixingParameter
      MuellerZeroAwareIntervalLDLHCertificate familyCertificate where
  coordinates := familyCoordinates

/-- The Mueller matrix selected by the barycentric family. -/
noncomputable def familyMueller (t : MixingParameter) : MuellerMatrix :=
  family.point muellerZeroAwareIntervalLDLHCertificatePointSpec t

/-- Expose the exact data-flow identity used by all downstream theorems. -/
theorem familyMueller_eq_barycentricPoint (t : MixingParameter) :
    familyMueller t =
      (familyCoordinates t).point muellerZeroAwareIntervalLDLHCertificatePointSpec := rfl

/-- Each parameter selects a point in the certificate's finite convex hull. -/
theorem familyMueller_mem_convexHull (t : MixingParameter) :
    familyMueller t ∈
      convexHull ℝ
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec) :=
  family.point_mem_convexHull
    muellerZeroAwareIntervalLDLHCertificatePointSpec t

/-- Checker acceptance proves covariance admissibility for every parameter,
not just for the two endpoints. -/
theorem familyMueller_covarianceAdmissible_of_check
    (hCheck :
      FiniteHullCertificateChecker.check
        muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
          true)
    (t : MixingParameter) :
    (familyMueller t).CovarianceAdmissible := by
  apply mem_muellerCovarianceAdmissibleCone.mp
  exact family.all_points_mem_cone_of_check
    muellerZeroAwareIntervalLDLHCertificatePointSpec hCheck t

/-- The certificate-selected Mueller family is exactly the convex mixture of
the two induced Jones endpoints. -/
theorem familyMueller_eq_weighted (t : MixingParameter) :
    familyMueller t =
      t.1 • inducedMueller JonesMat.quarterWavePlus +
        (1 - t.1) • inducedMueller JonesMat.quarterWaveMinus := by
  change
    (∑ index : Fin 2,
      (if index.val = 0 then t.1 else 1 - t.1) •
        ([plusCertificate, minusCertificate].get index).data.witnessReal) = _
  rw [Fin.sum_univ_two]
  norm_num
  rw [plus_witness_eq_inducedMueller, minus_witness_eq_inducedMueller]

/-- The two Jones-induced vertices are nondegenerate. -/
theorem family_endpoints_distinct :
    inducedMueller JonesMat.quarterWavePlus ≠
      inducedMueller JonesMat.quarterWaveMinus :=
  JonesMat.inducedMueller_quarterWavePlus_ne_minus

/-- The two checked certificate witnesses are distinct, not duplicated vertices. -/
theorem endpointWitnesses_distinct :
    plusCertificate.data.witnessReal ≠ minusCertificate.data.witnessReal := by
  rw [plus_witness_eq_inducedMueller, minus_witness_eq_inducedMueller]
  exact family_endpoints_distinct


theorem familyMueller_plusParameter :
    familyMueller plusParameter = inducedMueller JonesMat.quarterWavePlus := by
  rw [familyMueller_eq_weighted]
  simp [plusParameter]

theorem familyMueller_minusParameter :
    familyMueller minusParameter = inducedMueller JonesMat.quarterWaveMinus := by
  rw [familyMueller_eq_weighted]
  simp [minusParameter]


/-- Output Stokes state after the uncertain/mixture device acts on diagonal
linear input. -/
noncomputable def familyOutput (t : MixingParameter) : Stokes :=
  (familyMueller t).act Stokes.diagonal

/-- The output is produced by the selected certified family member. -/
theorem familyOutput_eq_action (t : MixingParameter) :
    familyOutput t = (familyMueller t).act Stokes.diagonal := rfl

/-- The family interpolates exactly between the two circular poles. -/
theorem familyOutput_eq (t : MixingParameter) :
    familyOutput t = ⟨1, 0, 0, 2 * t.1 - 1⟩ := by
  rw [familyOutput, familyMueller_eq_weighted,
    JonesMat.inducedMueller_quarterWavePlus,
    JonesMat.inducedMueller_quarterWaveMinus]
  apply Stokes.coordinates.injective
  funext i
  fin_cases i
  all_goals
    norm_num [MuellerMatrix.act, JonesMat.quarterWavePlusMueller,
      JonesMat.quarterWaveMinusMueller, Stokes.diagonal,
      Stokes.coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      ring

/-- The same output, stated as interpolation between the two repository
circular states. -/
theorem familyOutput_eq_circularInterpolation (t : MixingParameter) :
    familyOutput t =
      t.1 • Stokes.rightCircular +
        (1 - t.1) • Stokes.leftCircular := by
  rw [familyOutput_eq]
  ext <;>
    simp [Stokes.rightCircular, Stokes.leftCircular, Stokes.coordinates,
      Equiv.add_def, Equiv.smul_def] ; ring

theorem familyOutput_plusParameter :
    familyOutput plusParameter = Stokes.rightCircular := by
  rw [familyOutput_eq_circularInterpolation]
  simp [plusParameter]

theorem familyOutput_minusParameter :
    familyOutput minusParameter = Stokes.leftCircular := by
  rw [familyOutput_eq_circularInterpolation]
  simp [minusParameter]


/-- Every family output is in the physical Stokes cone. -/
theorem familyOutput_physical (t : MixingParameter) :
    (familyOutput t).Physical := by
  rw [familyOutput_eq]
  constructor
  · norm_num
  · dsimp
    nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)]

/-- Ideal six-analyzer full-Stokes measurement reconstructs every family
output exactly. -/
theorem familyOutput_reconstruct (t : MixingParameter) :
    IdealFullStokes.reconstruct
        (JonesMat.sixAnalyzerJonesMeasure (familyOutput t)) =
      familyOutput t :=
  JonesMat.sixAnalyzerJonesMeasure_reconstruct (familyOutput t)

/-- Paper-facing exact synthetic pipeline theorem. It keeps hull membership,
model action, circular interpolation, cone membership, and ideal readout in
one linked statement. -/
def CertifiedFamilyMember (t : MixingParameter) : Prop :=
  familyMueller t =
      t.1 • inducedMueller JonesMat.quarterWavePlus +
        (1 - t.1) • inducedMueller JonesMat.quarterWaveMinus ∧
    familyMueller t ∈
      convexHull ℝ
        (familyCertificate.vertexSet
          muellerZeroAwareIntervalLDLHCertificatePointSpec) ∧
    (familyMueller t).CovarianceAdmissible ∧
    familyOutput t = (familyMueller t).act Stokes.diagonal ∧
    familyOutput t =
      t.1 • Stokes.rightCircular +
        (1 - t.1) • Stokes.leftCircular ∧
    (familyOutput t).Physical ∧
    IdealFullStokes.reconstruct
        (JonesMat.sixAnalyzerJonesMeasure (familyOutput t)) =
      familyOutput t

theorem family_pipeline_certified_of_check
    (hCheck :
      FiniteHullCertificateChecker.check
        muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
          true)
    (t : MixingParameter) :
    CertifiedFamilyMember t := by
  unfold CertifiedFamilyMember
  exact
    ⟨familyMueller_eq_weighted t,
      familyMueller_mem_convexHull t,
      familyMueller_covarianceAdmissible_of_check hCheck t,
      familyOutput_eq_action t,
      familyOutput_eq_circularInterpolation t,
      familyOutput_physical t,
      familyOutput_reconstruct t⟩

/-- One theorem joining distinct Jones-derived certificate vertices to every
member of the certified convex family and its ideal full-Stokes readout. -/
theorem jonesFamilyCertificate_fullStokes_chain_of_check
    (hCheck :
      FiniteHullCertificateChecker.check
        muellerZeroAwareIntervalLDLHConeCertificateDecision familyCertificate =
          true) :
    plusCertificate.data.witnessReal ≠
        minusCertificate.data.witnessReal ∧
      ∀ t : MixingParameter, CertifiedFamilyMember t :=
  ⟨endpointWitnesses_distinct,
    family_pipeline_certified_of_check hCheck⟩

end JonesQuarterWaveFamilyCertificate

end Verification

end LeanPolar
