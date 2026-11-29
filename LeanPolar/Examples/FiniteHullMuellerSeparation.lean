module

public import LeanPolar.Examples.MuellerIntervalLDLHChecks
public import LeanPolar.Verification.FiniteBarycentricFamily
public import LeanPolar.Verification.FiniteHullConeAdapters
public meta import LeanPolar.Examples.MuellerIntervalLDLHChecks
public meta import LeanPolar.Verification.FiniteBarycentricFamily
public meta import LeanPolar.Verification.FiniteHullConeAdapters

/-!
# Correlation-preserving Mueller finite-hull separation

This exact fixture joins two distinct, opposite-sign QWP-derived covariance
vertices.  The one-parameter segment is certified through the finite-hull
cone interface.  Its coordinatewise Mueller box forgets the anticorrelation
between `M₂₃` and `M₃₂`; that larger box contains an explicit
covariance-indefinite matrix and the Task 12 rectangle checker does not accept
it.

The fixture is synthetic exact arithmetic.  Covariance admissibility here is
only positive semidefiniteness under LeanPolar's fixed Mueller-to-coherency
map, not passivity, reciprocity or device realizability.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Verification

namespace FiniteHullMuellerSeparation

open MuellerIntervalLDLHChecks

/-- Exact binary64 encoding of `17 / 16`.  Relative to the pure QWP fixture,
the extra `1 / 16` in `M₀₀` maps to an isotropic covariance floor `1 / 64`. -/
def seventeenSixteenthsBits : ℕ := 4607463893776728064

def qwpSmallFloorBits (plus : Bool) : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then seventeenSixteenthsBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if i.val = 2 ∧ j.val = 3 then
      if plus then negativeOneBits else oneBits
    else if i.val = 3 ∧ j.val = 2 then
      if plus then oneBits else negativeOneBits
    else zeroBits

def qwpSmallFloorData (plus : Bool) : Binary64MuellerIntervalData where
  targetLowerBits := qwpSmallFloorBits plus
  targetUpperBits := qwpSmallFloorBits plus
  witnessBits := qwpSmallFloorBits plus

def qwpSmallFloorCertificate (plus : Bool) : MuellerIntervalLDLHCertificate :=
  pointCertificateFromData (qwpSmallFloorData plus)

/-- The two exact point certificates are the vertices of the correlated
family. -/
def qwpHullCertificate : FiniteHullCertificate MuellerIntervalLDLHCertificate :=
  ⟨[qwpSmallFloorCertificate true, qwpSmallFloorCertificate false]⟩

example :
    MuellerIntervalLDLHCertificateChecker.check
      (qwpSmallFloorCertificate true) = true := by
  native_decide

example :
    MuellerIntervalLDLHCertificateChecker.check
      (qwpSmallFloorCertificate false) = true := by
  native_decide

example :
    FiniteHullCertificateChecker.check
      muellerIntervalLDLHConeCertificateDecision qwpHullCertificate = true := by
  native_decide

/-- The selected exact QWP-derived endpoints are genuinely distinct.  The
separation is witnessed directly in Mueller coordinate `(2,3)`. -/
theorem qwpHull_endpoints_distinct :
    muellerIntervalLDLHCertificatePointSpec.point
        (qwpSmallFloorCertificate true) ≠
      muellerIntervalLDLHCertificatePointSpec.point
        (qwpSmallFloorCertificate false) := by
  intro hEqual
  have hEntry := congrFun (congrFun hEqual (2 : Fin 4)) (3 : Fin 4)
  norm_num [muellerIntervalLDLHCertificatePointSpec,
    qwpSmallFloorCertificate, pointCertificateFromData, qwpSmallFloorData,
    Binary64MuellerIntervalData.witnessReal,
    Binary64MuellerIntervalData.witness, binary64MatrixToRat,
    qwpSmallFloorBits, negativeOneBits, oneBits, binary64ToRat,
    binary64MagnitudeRat, binary64SignThreshold, binary64ExponentField,
    binary64FractionField, binary64FractionModulus, binary64ExponentModulus]
    at hEntry

/-- Checker acceptance certifies a nonempty hull wholly inside the fixed
Mueller covariance-admissibility cone. -/
theorem qwpHull_nonempty_and_covarianceAdmissible :
    (convexHull ℝ
      (qwpHullCertificate.vertexSet
        muellerIntervalLDLHCertificatePointSpec)).Nonempty ∧
      convexHull ℝ
        (qwpHullCertificate.vertexSet
          muellerIntervalLDLHCertificatePointSpec) ⊆
        muellerCovarianceAdmissibleCone := by
  apply FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone
    muellerIntervalLDLHCertificatePointSpec
  native_decide

/-- Closed unit interval used as the shared scalar parameter. -/
def UnitParameter := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

def qwpWeights (t : UnitParameter) : Fin qwpHullCertificate.vertices.length → ℝ :=
  fun index => if index.val = 0 then t.1 else 1 - t.1

def qwpCoordinates (t : UnitParameter) :
    FiniteBarycentricCoordinates MuellerIntervalLDLHCertificate
      qwpHullCertificate where
  vertices_nonempty := by decide
  weight := qwpWeights t
  weight_nonnegative := by
    intro index
    fin_cases index
    · exact t.2.1
    · exact sub_nonneg.mpr t.2.2
  weight_sum_eq_one := by
    rw [Finset.sum_fin_eq_sum_range]
    norm_num [qwpWeights, qwpHullCertificate, Finset.sum_range_succ]

/-- The entire one-parameter correlated family uses the same two certified
vertices and explicit barycentric coordinates. -/
def qwpAffineFamily :
    FiniteBarycentricFamily UnitParameter MuellerIntervalLDLHCertificate
      qwpHullCertificate where
  coordinates := qwpCoordinates

theorem qwpAffineFamily_all_covarianceAdmissible :
    ∀ t,
      qwpAffineFamily.point muellerIntervalLDLHCertificatePointSpec t ∈
        muellerCovarianceAdmissibleCone := by
  apply qwpAffineFamily.all_points_mem_cone_of_check
    muellerIntervalLDLHCertificatePointSpec
  native_decide

/-- Coordinatewise hull of the two endpoints.  Only `M₂₃` and `M₃₂` vary;
their required anticorrelation has been forgotten. -/
def axisLowerBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then seventeenSixteenthsBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then
      negativeOneBits
    else zeroBits

def axisUpperBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then seventeenSixteenthsBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then
      oneBits
    else zeroBits

def axisWitnessBits : Matrix (Fin 4) (Fin 4) ℕ :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then seventeenSixteenthsBits
    else if i.val = 1 ∧ j.val = 1 then oneBits
    else zeroBits

def axisAlignedData : Binary64MuellerIntervalData where
  targetLowerBits := axisLowerBits
  targetUpperBits := axisUpperBits
  witnessBits := axisWitnessBits

def axisAlignedCertificate : MuellerIntervalLDLHCertificate :=
  pointCertificateFromData axisAlignedData

/-- Set-theoretic view of the widened coordinatewise Mueller rectangle. -/
def axisAlignedBoxSet : Set MuellerMatrix :=
  {M | MuellerMatrixInBox M axisAlignedData.targetBox}

/-- Componentwise real interval boxes are convex.  This theorem records the
fact locally for the widened rectangle used by the separation fixture. -/
theorem axisAlignedBoxSet_convex : Convex ℝ axisAlignedBoxSet := by
  intro left hLeft right hRight a b ha hb hab
  change MuellerMatrixInBox left axisAlignedData.targetBox at hLeft
  change MuellerMatrixInBox right axisAlignedData.targetBox at hRight
  change MuellerMatrixInBox (a • left + b • right) axisAlignedData.targetBox
  intro i j
  rcases hLeft i j with ⟨hLeftLower, hLeftUpper⟩
  rcases hRight i j with ⟨hRightLower, hRightUpper⟩
  change
    (((axisAlignedData.targetBox i j).lower : ℚ) : ℝ) ≤
        a * left i j + b * right i j ∧
      a * left i j + b * right i j ≤
        (((axisAlignedData.targetBox i j).upper : ℚ) : ℝ)
  constructor
  · calc
      (((axisAlignedData.targetBox i j).lower : ℚ) : ℝ) =
          a * (((axisAlignedData.targetBox i j).lower : ℚ) : ℝ) +
            b * (((axisAlignedData.targetBox i j).lower : ℚ) : ℝ) := by
              rw [← add_mul, hab, one_mul]
      _ ≤ a * left i j + b * right i j :=
        add_le_add
          (mul_le_mul_of_nonneg_left hLeftLower ha)
          (mul_le_mul_of_nonneg_left hRightLower hb)
  · calc
      a * left i j + b * right i j ≤
          a * (((axisAlignedData.targetBox i j).upper : ℚ) : ℝ) +
            b * (((axisAlignedData.targetBox i j).upper : ℚ) : ℝ) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hLeftUpper ha)
          (mul_le_mul_of_nonneg_left hRightUpper hb)
      _ = (((axisAlignedData.targetBox i j).upper : ℚ) : ℝ) := by
        rw [← add_mul, hab, one_mul]

/-- Each selected QWP-derived endpoint belongs to the widened axis-aligned
rectangle. -/
theorem qwpSmallFloorPoint_mem_axisAlignedBox (plus : Bool) :
    muellerIntervalLDLHCertificatePointSpec.point
        (qwpSmallFloorCertificate plus) ∈ axisAlignedBoxSet := by
  cases plus <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [axisAlignedBoxSet, muellerIntervalLDLHCertificatePointSpec,
      qwpSmallFloorCertificate, pointCertificateFromData, qwpSmallFloorData,
      Binary64MuellerIntervalData.witnessReal,
      Binary64MuellerIntervalData.witness, binary64MatrixToRat,
      qwpSmallFloorBits, axisAlignedData,
      Binary64MuellerIntervalData.targetBox, axisLowerBits, axisUpperBits,
      seventeenSixteenthsBits, oneBits, negativeOneBits, zeroBits,
      binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus, RationalIntervalContainsReal]

/-- Both explicit endpoint certificates select states inside the widened
axis-aligned rectangle. -/
theorem qwpHull_both_endpoints_mem_axisAlignedBox :
    muellerIntervalLDLHCertificatePointSpec.point
          (qwpSmallFloorCertificate true) ∈ axisAlignedBoxSet ∧
      muellerIntervalLDLHCertificatePointSpec.point
          (qwpSmallFloorCertificate false) ∈ axisAlignedBoxSet :=
  ⟨qwpSmallFloorPoint_mem_axisAlignedBox true,
    qwpSmallFloorPoint_mem_axisAlignedBox false⟩

/-- Every selected vertex of the correlated certificate belongs to the
widened coordinatewise rectangle. -/
theorem qwpHull_vertexSet_subset_axisAlignedBox :
    qwpHullCertificate.vertexSet
        muellerIntervalLDLHCertificatePointSpec ⊆ axisAlignedBoxSet := by
  intro state hState
  rcases hState with ⟨vertex, hVertex, rfl⟩
  simp only [qwpHullCertificate, List.mem_cons, List.not_mem_nil, or_false] at hVertex
  rcases hVertex with hVertex | hVertex
  · subst vertex
    exact qwpSmallFloorPoint_mem_axisAlignedBox true
  · subst vertex
    exact qwpSmallFloorPoint_mem_axisAlignedBox false

/-- The complete certified hull is contained in the widened axis-aligned
rectangle. -/
theorem qwpHull_subset_axisAlignedBox :
    convexHull ℝ
        (qwpHullCertificate.vertexSet
          muellerIntervalLDLHCertificatePointSpec) ⊆
      axisAlignedBoxSet :=
  convexHull_min qwpHull_vertexSet_subset_axisAlignedBox
    axisAlignedBoxSet_convex

/-- Every parameterized point of the exact correlated segment lies inside the
widened axis-aligned rectangle. -/
theorem qwpAffineFamily_all_mem_axisAlignedBox :
    ∀ t,
      qwpAffineFamily.point muellerIntervalLDLHCertificatePointSpec t ∈
        axisAlignedBoxSet := by
  intro t
  exact qwpHull_subset_axisAlignedBox
    (qwpAffineFamily.point_mem_convexHull
      muellerIntervalLDLHCertificatePointSpec t)

/-- The Task 12 sufficient rectangle checker does not accept the widened
axis-aligned rectangle.  The explicit witness below proves that the rectangle
itself is genuinely unsafe.  Calling this result `unknown` is appropriate only
when using the failed rectangle check to reason about the original correlated
family: that family is safe, but the axis-aligned abstraction is too coarse. -/
theorem axisAlignedRectangle_checker_nonaccepts :
    MuellerIntervalLDLHCertificateChecker.check axisAlignedCertificate = false := by
  native_decide

/-- A coordinatewise box member that violates the endpoint anticorrelation. -/
noncomputable def badIndependentSigns : MuellerMatrix :=
  fun i j =>
    if i.val = 0 ∧ j.val = 0 then 17 / 16
    else if i.val = 1 ∧ j.val = 1 then 1
    else if (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) then 1
    else 0

noncomputable def badQuadraticWitness : Fin 4 → ℂ :=
  ![0, Complex.I, 1, 0]

theorem badIndependentSigns_mem_axisAlignedBox :
    MuellerMatrixInBox badIndependentSigns axisAlignedData.targetBox := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [badIndependentSigns, axisAlignedData,
      Binary64MuellerIntervalData.targetBox, axisLowerBits, axisUpperBits,
      seventeenSixteenthsBits, oneBits, negativeOneBits, zeroBits,
      binary64ToRat, binary64MagnitudeRat, binary64SignThreshold,
      binary64ExponentField, binary64FractionField, binary64FractionModulus,
      binary64ExponentModulus, RationalIntervalContainsReal]

/-- Independent semantic witness that the widened rectangle is genuinely too
large: its equal-sign member has a negative quadratic form in the `(1,2)`
covariance block. -/
theorem badIndependentSigns_not_covarianceAdmissible :
    ¬ badIndependentSigns.CovarianceAdmissible := by
  intro h
  have hquad := h.dotProduct_mulVec_nonneg badQuadraticWitness
  norm_num [badIndependentSigns, MuellerMatrix.CovarianceAdmissible,
    muellerToCoherency, dotProduct, Matrix.mulVec, Fin.sum_univ_succ,
    badQuadraticWitness, Complex.star_def] at hquad
  rw [Complex.le_def] at hquad
  norm_num at hquad

/-- The explicit equal-sign box member is outside the covariance-admissible
cone. -/
theorem badIndependentSigns_not_mem_covarianceAdmissibleCone :
    badIndependentSigns ∉ muellerCovarianceAdmissibleCone := by
  exact badIndependentSigns_not_covarianceAdmissible

/-- The bad coordinatewise box member cannot belong to the certified
correlated hull, because that hull is wholly covariance admissible. -/
theorem badIndependentSigns_not_mem_qwpHull :
    badIndependentSigns ∉
      convexHull ℝ
        (qwpHullCertificate.vertexSet
          muellerIntervalLDLHCertificatePointSpec) := by
  intro hHull
  exact badIndependentSigns_not_mem_covarianceAdmissibleCone
    (qwpHull_nonempty_and_covarianceAdmissible.2 hHull)

/-- Paper-facing exact separation theorem.

The two distinct QWP-derived endpoint fixtures generate a nonempty certified
hull contained in both the covariance-admissible cone and its coordinatewise
axis-aligned box.  The latter is a strict over-approximation for safety: it
also contains an explicit state lying outside both the cone and the certified
hull. -/
theorem qwpFiniteHull_axisAlignedBox_separation :
    muellerIntervalLDLHCertificatePointSpec.point
          (qwpSmallFloorCertificate true) ≠
        muellerIntervalLDLHCertificatePointSpec.point
          (qwpSmallFloorCertificate false) ∧
      (convexHull ℝ
        (qwpHullCertificate.vertexSet
          muellerIntervalLDLHCertificatePointSpec)).Nonempty ∧
      convexHull ℝ
          (qwpHullCertificate.vertexSet
            muellerIntervalLDLHCertificatePointSpec) ⊆
        muellerCovarianceAdmissibleCone ∧
      convexHull ℝ
          (qwpHullCertificate.vertexSet
            muellerIntervalLDLHCertificatePointSpec) ⊆
        axisAlignedBoxSet ∧
      ∃ state,
        state ∈ axisAlignedBoxSet ∧
          state ∉ muellerCovarianceAdmissibleCone ∧
          state ∉
            convexHull ℝ
              (qwpHullCertificate.vertexSet
                muellerIntervalLDLHCertificatePointSpec) := by
  refine ⟨qwpHull_endpoints_distinct,
    qwpHull_nonempty_and_covarianceAdmissible.1,
    qwpHull_nonempty_and_covarianceAdmissible.2,
    qwpHull_subset_axisAlignedBox, badIndependentSigns, ?_⟩
  exact ⟨badIndependentSigns_mem_axisAlignedBox,
    badIndependentSigns_not_mem_covarianceAdmissibleCone,
    badIndependentSigns_not_mem_qwpHull⟩

end FiniteHullMuellerSeparation

end Verification

end LeanPolar
