module

public import LeanPolar.Verification.Binary64
public import LeanPolar.Verification.GramResidualEnclosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Finite binary64 witness to exact Gram-residual enclosure

All target and factor values are derived from raw binary64 fields.  A numerical
routine may search for the factor, but the exact residual box and PSD decision
are recomputed by Lean.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

structure Binary64GramWitnessData (n k : Type) where
  centerBits : Matrix n n ℕ
  radiusBits : Matrix n n ℕ
  targetLowerBits : Matrix n n ℕ
  targetUpperBits : Matrix n n ℕ
  factorBits : Matrix n k ℕ

namespace Binary64GramWitnessData

def center {n k : Type} (data : Binary64GramWitnessData n k) : Matrix n n ℚ :=
  binary64MatrixToRat data.centerBits

def radius {n k : Type} (data : Binary64GramWitnessData n k) : Matrix n n ℚ :=
  binary64MatrixToRat data.radiusBits

def targetBox {n k : Type}
    (data : Binary64GramWitnessData n k) : RationalMatrixBox n :=
  fun i j =>
    ⟨binary64ToRat (data.targetLowerBits i j),
      binary64ToRat (data.targetUpperBits i j)⟩

def factor {n k : Type}
    (data : Binary64GramWitnessData n k) : RationalGramFactor n k :=
  binary64MatrixToRat data.factorBits

/-- Exact interval subtraction of the recomputed Gram point from the target
box.  No residual endpoint supplied by the numerical routine is trusted. -/
def residualBox {n k : Type} [Fintype k]
    (data : Binary64GramWitnessData n k) : RationalMatrixBox n :=
  fun i j =>
    ⟨(data.targetBox i j).lower - rationalGramEntry data.factor i j,
      (data.targetBox i j).upper - rationalGramEntry data.factor i j⟩

def enclosure {n k : Type} [Fintype k]
    (data : Binary64GramWitnessData n k) :
    RationalGramResidualEnclosure n k :=
  ⟨data.targetBox, data.factor, data.residualBox⟩

/-- Every serialized scalar used by the checker is a finite binary64 object. -/
def Finite {n k : Type} (data : Binary64GramWitnessData n k) : Prop :=
  Binary64MatrixFinite data.centerBits ∧
    Binary64MatrixFinite data.radiusBits ∧
    Binary64MatrixFinite data.targetLowerBits ∧
    Binary64MatrixFinite data.targetUpperBits ∧
    Binary64MatrixFinite data.factorBits

instance {n k : Type} [Fintype n] [Fintype k]
    (data : Binary64GramWitnessData n k) : Decidable data.Finite := by
  unfold Finite
  infer_instance

/-- The exact decoded center and radius matrices are symmetric. -/
def CenterRadiusSymmetric {n k : Type}
    (data : Binary64GramWitnessData n k) : Prop :=
  ∀ i j,
    data.center i j = data.center j i ∧
    data.radius i j = data.radius j i

instance {n k : Type} [Fintype n]
    (data : Binary64GramWitnessData n k) :
    Decidable data.CenterRadiusSymmetric := by
  unfold CenterRadiusSymmetric
  infer_instance

/-- Serialized lower and upper endpoints outwardly enclose the exact decoded
center-plus-radius specification. -/
def OutwardRounded {n k : Type}
    (data : Binary64GramWitnessData n k) : Prop :=
  ∀ i j,
    0 ≤ data.radius i j ∧
    (data.targetBox i j).lower ≤ data.center i j - data.radius i j ∧
    data.center i j + data.radius i j ≤ (data.targetBox i j).upper

instance {n k : Type} [Fintype n]
    (data : Binary64GramWitnessData n k) : Decidable data.OutwardRounded := by
  unfold OutwardRounded
  infer_instance

/-- At least one declared center-radius diagonal coordinate has positive
radius.  This is an evidence-quality policy for a genuinely non-point input
uncertainty set, separate from PSD soundness. -/
def CenterRadiusHasPositiveDiagonalRadius {n k : Type}
    (data : Binary64GramWitnessData n k) : Prop :=
  ∃ i, 0 < data.radius i i

instance {n k : Type} [Fintype n]
    (data : Binary64GramWitnessData n k) :
    Decidable data.CenterRadiusHasPositiveDiagonalRadius := by
  unfold CenterRadiusHasPositiveDiagonalRadius
  infer_instance

/-- Exact-rational axis-aligned box declared by the decoded center and radius. -/
def centerRadiusBox {n k : Type}
    (data : Binary64GramWitnessData n k) : RationalMatrixBox n :=
  fun i j =>
    ⟨data.center i j - data.radius i j,
      data.center i j + data.radius i j⟩

/-- Exact-real matrix membership in the decoded center-radius specification. -/
def CenterRadiusContainsReal {n k : Type}
    (data : Binary64GramWitnessData n k) (state : Matrix n n ℝ) : Prop :=
  RealMatrixInBox state data.centerRadiusBox

/-- Complete executable mathematical safety predicate. -/
def Safe {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (data : Binary64GramWitnessData n k) : Prop :=
  data.Finite ∧
    data.CenterRadiusSymmetric ∧
    data.OutwardRounded ∧
    data.CenterRadiusHasPositiveDiagonalRadius ∧
    MatrixBoxHasPositiveDiagonalWidth data.residualBox ∧
    GramResidualBoxSafe data.enclosure

instance {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    (data : Binary64GramWitnessData n k) : Decidable data.Safe := by
  unfold Safe
  infer_instance

theorem Safe.finite {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) : data.Finite :=
  hSafe.1

theorem Safe.symmetric {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]
    {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) : data.CenterRadiusSymmetric :=
  hSafe.2.1

theorem Safe.outwardRounded {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) : data.OutwardRounded :=
  hSafe.2.2.1

theorem Safe.gramResidualSafe {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) : GramResidualBoxSafe data.enclosure :=
  hSafe.2.2.2.2.2

theorem Safe.centerRadiusPositiveDiagonalRadius {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) : data.CenterRadiusHasPositiveDiagonalRadius :=
  hSafe.2.2.2.1

theorem Safe.positiveDiagonalWidth {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) :
    MatrixBoxHasPositiveDiagonalWidth data.residualBox :=
  hSafe.2.2.2.2.1

theorem centerRadiusBox_ordered {n k : Type}
    {data : Binary64GramWitnessData n k}
    (hOutward : data.OutwardRounded) :
    MatrixBoxOrdered data.centerRadiusBox := by
  intro i j
  rcases hOutward i j with ⟨hRadius, _, _⟩
  simp only [centerRadiusBox, RationalInterval.Ordered]
  linarith

theorem centerRadiusBox_symmetryCompatible {n k : Type}
    {data : Binary64GramWitnessData n k}
    (hSymmetric : data.CenterRadiusSymmetric)
    (hOutward : data.OutwardRounded) :
    MatrixBoxSymmetryCompatible data.centerRadiusBox := by
  intro i j
  rcases hSymmetric i j with ⟨hCenter, hRadius⟩
  rcases hOutward i j with ⟨hRadiusNonnegative, _, _⟩
  simp only [centerRadiusBox, rationalIntervalsOverlap]
  rw [← hCenter, ← hRadius]
  simp only [max_self, min_self]
  linarith

theorem centerRadiusBox_positiveDiagonalWidth {n k : Type}
    {data : Binary64GramWitnessData n k}
    (hPositive : data.CenterRadiusHasPositiveDiagonalRadius) :
    MatrixBoxHasPositiveDiagonalWidth data.centerRadiusBox := by
  rcases hPositive with ⟨i, hRadius⟩
  refine ⟨i, ?_⟩
  simp only [centerRadiusBox]
  linarith

/-- The declared exact center-radius set is contained in the serialized
outward target box. -/
theorem centerRadiusContainsReal_in_targetBox {n k : Type}
    {data : Binary64GramWitnessData n k} {state : Matrix n n ℝ}
    (hOutward : data.OutwardRounded)
    (hContains : data.CenterRadiusContainsReal state) :
    RealMatrixInBox state data.targetBox := by
  intro i j
  rcases hOutward i j with ⟨_hRadius, hLowerRat, hUpperRat⟩
  rcases hContains i j with ⟨hLowerState, hUpperState⟩
  have hLowerReal :
      ((data.targetBox i j).lower : ℝ) ≤
        ((data.center i j - data.radius i j : ℚ) : ℝ) := by
    exact_mod_cast hLowerRat
  have hUpperReal :
      ((data.center i j + data.radius i j : ℚ) : ℝ) ≤
        ((data.targetBox i j).upper : ℝ) := by
    exact_mod_cast hUpperRat
  exact ⟨hLowerReal.trans hLowerState, hUpperState.trans hUpperReal⟩

/-- Every accepted finite artifact has a concrete symmetric target member. -/
theorem Safe.nonempty {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) :
    ∃ state, SymmetricRealMatrixInBox state data.targetBox := by
  exact gramResidualBoxSafe_nonempty hSafe.gramResidualSafe

/-- Positive diagonal width guarantees two distinct symmetric targets. -/
theorem Safe.nonsingleton {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) :
    ∃ left right,
      SymmetricRealMatrixInBox left data.targetBox ∧
      SymmetricRealMatrixInBox right data.targetBox ∧ left ≠ right := by
  exact gramResidualBoxSafe_nonsingleton hSafe.gramResidualSafe
    hSafe.positiveDiagonalWidth

/-- Every accepted artifact has a concrete symmetric member of the declared
center-radius uncertainty set itself, not only of its outward target box. -/
theorem Safe.centerRadius_nonempty {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) :
    ∃ state, state.IsHermitian ∧ data.CenterRadiusContainsReal state := by
  refine ⟨symmetricMatrixBoxWitness data.centerRadiusBox,
    symmetricMatrixBoxWitness_isHermitian data.centerRadiusBox, ?_⟩
  exact symmetricMatrixBoxWitness_in_box
    (centerRadiusBox_symmetryCompatible hSafe.symmetric hSafe.outwardRounded)

/-- The declared center-radius set is genuinely non-point under the checked
positive-radius policy. -/
theorem Safe.centerRadius_nonsingleton {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) :
    ∃ left right,
      (left.IsHermitian ∧ data.CenterRadiusContainsReal left) ∧
      (right.IsHermitian ∧ data.CenterRadiusContainsReal right) ∧
      left ≠ right := by
  have hOrdered := centerRadiusBox_ordered hSafe.outwardRounded
  have hCompatible :=
    centerRadiusBox_symmetryCompatible hSafe.symmetric hSafe.outwardRounded
  rcases centerRadiusBox_positiveDiagonalWidth
      hSafe.centerRadiusPositiveDiagonalRadius with ⟨i, hWidth⟩
  refine ⟨symmetricMatrixBoxWitness data.centerRadiusBox,
    symmetricMatrixBoxUpperDiagonalWitness data.centerRadiusBox,
    ⟨symmetricMatrixBoxWitness_isHermitian data.centerRadiusBox,
      symmetricMatrixBoxWitness_in_box hCompatible⟩,
    ⟨symmetricMatrixBoxUpperDiagonalWitness_isHermitian data.centerRadiusBox,
      symmetricMatrixBoxUpperDiagonalWitness_in_box hOrdered hCompatible⟩, ?_⟩
  intro hEqual
  have hEntry := congrFun (congrFun hEqual i) i
  simp [symmetricMatrixBoxWitness,
    symmetricMatrixBoxUpperDiagonalWitness,
    rationalOverlapRepresentative] at hEntry
  exact (ne_of_lt hWidth) hEntry

/-- Soundness for every symmetric exact-real target in the outward box. -/
theorem Safe.posSemidef {n k : Type} [Fintype n] [DecidableEq n]
    [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) {state : Matrix n n ℝ}
    (hContains : SymmetricRealMatrixInBox state data.targetBox) :
    state.PosSemidef := by
  exact gramResidualBoxSafe_posSemidef hSafe.gramResidualSafe hContains

/-- End-to-end exact statement from the decoded center-radius specification. -/
theorem Safe.centerRadius_posSemidef {n k : Type} [Fintype n]
    [DecidableEq n] [Fintype k] {data : Binary64GramWitnessData n k}
    (hSafe : data.Safe) {state : Matrix n n ℝ}
    (hHermitian : state.IsHermitian)
    (hContains : data.CenterRadiusContainsReal state) : state.PosSemidef := by
  apply hSafe.posSemidef
  exact ⟨hHermitian,
    centerRadiusContainsReal_in_targetBox hSafe.outwardRounded hContains⟩

end Binary64GramWitnessData

end Verification

end LeanPolar
