module

public import LeanPolar.Verification.FiniteBarycentricFamily
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Exact corner certificates for normalized parameter boxes

This module gives the dimension-generic `2 ^ n` corner adapter for a normalized
parameter box.  A parameter is a function `Fin n → [0, 1]`; a corner is a
Boolean function on the same coordinates.  The usual multilinear weights are
proved nonnegative and normalized, so they instantiate
`FiniteBarycentricCoordinates` without adding a new trust assumption.

For an affine state family `base + ∑ i, t i • direction i`, the weighted sum of
the exact Boolean corners is proved equal to the affine state itself.  The
mathematics is valid for every finite `n`.  The Task 13B operational cap
`n ≤ 8` is recorded separately as metadata and does not weaken the theorem.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

namespace NormalizedUnitBox

universe u

/-- One normalized real coordinate together with its exact interval proof. -/
abbrev Coordinate := {t : ℝ // 0 ≤ t ∧ t ≤ 1}

/-- A point of the normalized `n`-parameter box. -/
abbrev Parameter (n : ℕ) := Fin n → Coordinate

/-- One of the exact Boolean corners of the normalized box. -/
abbrev Corner (n : ℕ) := Fin n → Bool

/-- The factor contributed by one coordinate to a multilinear corner weight. -/
def factor {n : ℕ} (parameter : Parameter n) (corner : Corner n)
    (index : Fin n) : ℝ :=
  if corner index then (parameter index : ℝ) else 1 - (parameter index : ℝ)

/-- The exact multilinear/barycentric weight of a Boolean box corner. -/
def weight {n : ℕ} (parameter : Parameter n) (corner : Corner n) : ℝ :=
  ∏ index, factor parameter corner index

/-- Every multilinear box-corner weight is nonnegative. -/
theorem weight_nonnegative {n : ℕ} (parameter : Parameter n)
    (corner : Corner n) : 0 ≤ weight parameter corner := by
  apply Finset.prod_nonneg
  intro index _
  cases hCorner : corner index with
  | false =>
      simp [factor, hCorner, sub_nonneg.mpr (parameter index).property.2]
  | true =>
      simp [factor, hCorner, (parameter index).property.1]

/-- The `2 ^ n` multilinear weights sum exactly to one. -/
theorem weight_sum_eq_one {n : ℕ} (parameter : Parameter n) :
    ∑ corner : Corner n, weight parameter corner = 1 := by
  have hProductSum :=
    Finset.sum_prod_piFinset
      (R := ℝ) (s := (Finset.univ : Finset Bool))
      (g := fun index bit =>
        if bit then (parameter index : ℝ) else 1 - (parameter index : ℝ))
  rw [Fintype.piFinset_univ] at hProductSum
  simpa [weight, factor] using hProductSum

/-- The exact number of Boolean corners is `2 ^ n`. -/
theorem corner_count_eq_pow_two (n : ℕ) :
    Fintype.card (Corner n) = 2 ^ n := by
  simp [Corner]

/-- Proof-side exact enumeration of all Boolean corners.

The equivalence supplies a mathematical ordering.  Executable artifacts must
serialize their explicit corner list and record the metadata below; this
noncomputable definition is not presented as an artifact generator. -/
noncomputable def cornerHullCertificate (n : ℕ) :
    FiniteHullCertificate (Corner n) where
  vertices := List.ofFn (Fintype.equivFin (Corner n)).symm

@[simp] theorem cornerHullCertificate_vertices_length (n : ℕ) :
    (cornerHullCertificate n).vertices.length = Fintype.card (Corner n) := by
  simp [cornerHullCertificate]

/-- The precise equivalence between indices in the proof-side corner list and
Boolean corners. -/
noncomputable def cornerIndexEquiv (n : ℕ) :
    Fin (cornerHullCertificate n).vertices.length ≃ Corner n :=
  (finCongr (cornerHullCertificate_vertices_length n)).trans
      (Fintype.equivFin (Corner n)).symm

@[simp] theorem cornerHullCertificate_get (n : ℕ)
    (index : Fin (cornerHullCertificate n).vertices.length) :
    (cornerHullCertificate n).vertices.get index = cornerIndexEquiv n index := by
  simp only [cornerHullCertificate, List.get_ofFn, cornerIndexEquiv]
  apply congrArg (Fintype.equivFin (Corner n)).symm
  apply Fin.ext
  rfl

/-- The multilinear weights as explicit coordinates over the exact corner
enumeration used by `cornerHullCertificate`. -/
noncomputable def barycentricCoordinates {n : ℕ} (parameter : Parameter n) :
    FiniteBarycentricCoordinates (Corner n) (cornerHullCertificate n) where
  vertices_nonempty := by
    rw [show (cornerHullCertificate n).vertices.length =
        Fintype.card (Corner n) by
      simp]
    exact Fintype.card_pos_iff.mpr ⟨fun _ => false⟩
  weight := fun index =>
    weight parameter (cornerIndexEquiv n index)
  weight_nonnegative := fun index =>
    weight_nonnegative parameter (cornerIndexEquiv n index)
  weight_sum_eq_one := by
    calc
      (∑ index, weight parameter (cornerIndexEquiv n index)) =
          ∑ corner : Corner n, weight parameter corner := by
        exact Equiv.sum_comp (cornerIndexEquiv n) (weight parameter)
      _ = 1 := weight_sum_eq_one parameter

/-- The normalized box as a reusable `FiniteBarycentricFamily` over its exact
Boolean-corner certificate. -/
noncomputable def barycentricFamily (n : ℕ) :
    FiniteBarycentricFamily (Parameter n) (Corner n)
      (cornerHullCertificate n) where
  coordinates := barycentricCoordinates

/-- Operational metadata for the Task 13B bounded-corner implementation.

The cap is deliberately not an assumption of any mathematical theorem in this
module: it only records that a concrete proof-side instance or generated
artifact intends to enumerate at most eight shared parameters (at most 256
corners). -/
structure EnumerationMetadata (n : ℕ) where
  parameter_count_at_most_eight : n ≤ 8

/-- Parameter count recorded by a bounded unit-box instance. -/
def EnumerationMetadata.parameterCount {n : ℕ} (_ : EnumerationMetadata n) : ℕ := n

/-- Frozen Task 13B operational parameter cap. -/
def EnumerationMetadata.parameterCap {n : ℕ} (_ : EnumerationMetadata n) : ℕ := 8

/-- Exact Boolean-corner count recorded by a bounded unit-box instance. -/
def EnumerationMetadata.vertexCount {n : ℕ} (_ : EnumerationMetadata n) : ℕ := 2 ^ n

@[simp] theorem EnumerationMetadata.parameterCap_eq_eight {n : ℕ}
    (metadata : EnumerationMetadata n) : metadata.parameterCap = 8 := rfl

@[simp] theorem EnumerationMetadata.vertexCount_eq_pow_two {n : ℕ}
    (metadata : EnumerationMetadata n) : metadata.vertexCount = 2 ^ n := rfl

/-- The operational cap implies that exact enumeration uses at most 256
corners. -/
theorem EnumerationMetadata.corner_count_at_most_256 {n : ℕ}
    (metadata : EnumerationMetadata n) :
    metadata.vertexCount ≤ 256 := by
  rw [EnumerationMetadata.vertexCount_eq_pow_two]
  simpa using
    (Nat.pow_le_pow_right (n := 2) (by norm_num)
      metadata.parameter_count_at_most_eight)

/-- The affine state attached to one Boolean corner. -/
def cornerPoint {n : ℕ} {State : Type u}
    [AddCommGroup State] [Module ℝ State]
    (base : State) (direction : Fin n → State) (corner : Corner n) : State :=
  base + ∑ index, if corner index then direction index else 0

/-- The exact weighted sum of all Boolean corners. -/
def weightedCornerPoint {n : ℕ} {State : Type u}
    [AddCommGroup State] [Module ℝ State]
    (base : State) (direction : Fin n → State) (parameter : Parameter n) : State :=
  ∑ corner : Corner n,
    weight parameter corner • cornerPoint base direction corner

/-- A factor family whose product selects only the corners with a true bit in
one distinguished coordinate. -/
private def selectedFactor {n : ℕ} (parameter : Parameter n)
    (selected index : Fin n) (bit : Bool) : ℝ :=
  if index = selected then
    if bit then (parameter index : ℝ) else 0
  else if bit then (parameter index : ℝ) else 1 - (parameter index : ℝ)

private theorem prod_selectedFactor {n : ℕ} (parameter : Parameter n)
    (selected : Fin n) (corner : Corner n) :
    (∏ index, selectedFactor parameter selected index (corner index)) =
      if corner selected then weight parameter corner else 0 := by
  cases hSelected : corner selected with
  | false =>
      have hZero :
          selectedFactor parameter selected selected (corner selected) = 0 := by
        simp [selectedFactor, hSelected]
      rw [Finset.prod_eq_zero (Finset.mem_univ selected) hZero]
      simp
  | true =>
      simp only [if_true]
      apply Finset.prod_congr rfl
      intro index _
      by_cases hIndex : index = selected
      · subst index
        simp [selectedFactor, factor, hSelected]
      · simp [selectedFactor, factor, hIndex]

/-- The total weight of corners whose selected bit is true is exactly the
corresponding normalized coordinate. -/
private theorem selected_weight_sum_eq_coordinate {n : ℕ}
    (parameter : Parameter n) (selected : Fin n) :
    (∑ corner : Corner n,
      if corner selected then weight parameter corner else 0) =
        (parameter selected : ℝ) := by
  have hProductSum :=
    Finset.sum_prod_piFinset
      (R := ℝ) (s := (Finset.univ : Finset Bool))
      (g := selectedFactor parameter selected)
  rw [Fintype.piFinset_univ] at hProductSum
  have hExpanded :
      (∑ corner : Corner n,
        ∏ index, selectedFactor parameter selected index (corner index)) =
          ∏ index, ∑ bit : Bool,
            selectedFactor parameter selected index bit := by
    simpa using hProductSum
  calc
    (∑ corner : Corner n,
        if corner selected then weight parameter corner else 0) =
        ∑ corner : Corner n,
          ∏ index, selectedFactor parameter selected index (corner index) := by
      apply Finset.sum_congr rfl
      intro corner _
      exact (prod_selectedFactor parameter selected corner).symm
    _ = ∏ index, ∑ bit : Bool,
          selectedFactor parameter selected index bit := hExpanded
    _ = (parameter selected : ℝ) := by
      simp [selectedFactor]

/-- Multilinear interpolation of the exact Boolean corners recovers the
original affine family point. -/
theorem weightedCornerPoint_eq_affine {n : ℕ} {State : Type u}
    [AddCommGroup State] [Module ℝ State]
    (base : State) (direction : Fin n → State) (parameter : Parameter n) :
    weightedCornerPoint base direction parameter =
      base + ∑ index, (parameter index : ℝ) • direction index := by
  unfold weightedCornerPoint cornerPoint
  simp_rw [smul_add, Finset.smul_sum]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [weight_sum_eq_one]
  simp only [one_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro index _
  calc
    (∑ corner : Corner n,
        weight parameter corner •
          if corner index then direction index else 0) =
        ∑ corner : Corner n,
          (if corner index then weight parameter corner else 0) •
            direction index := by
      apply Finset.sum_congr rfl
      intro corner _
      cases hCorner : corner index with
      | false => simp
      | true => simp
    _ = (∑ corner : Corner n,
          if corner index then weight parameter corner else 0) •
            direction index := by
      rw [Finset.sum_smul]
    _ = (parameter index : ℝ) • direction index := by
      rw [selected_weight_sum_eq_coordinate]

/-- The exact box adapter evaluates through the existing
`FiniteBarycentricFamily` API to the same affine state. -/
theorem barycentricFamily_point_eq_affine
    {n : ℕ} {State : Type u} {Payload : Type*}
    [AddCommGroup State] [Module ℝ State]
    {cornerDecision : ConeCertificateDecision (Corner n) Payload}
    (pointSpec :
      ConeCertificatePointSpec State (Corner n) Payload cornerDecision)
    (base : State) (direction : Fin n → State)
    (hPoint : ∀ corner,
      pointSpec.point corner = cornerPoint base direction corner)
    (parameter : Parameter n) :
    (barycentricFamily n).point pointSpec parameter =
      base + ∑ index, (parameter index : ℝ) • direction index := by
  calc
    (barycentricFamily n).point pointSpec parameter =
        weightedCornerPoint base direction parameter := by
      unfold FiniteBarycentricFamily.point barycentricFamily
      unfold FiniteBarycentricCoordinates.point barycentricCoordinates
      unfold weightedCornerPoint
      calc
        (∑ index : Fin (cornerHullCertificate n).vertices.length,
            weight parameter (cornerIndexEquiv n index) •
              pointSpec.point
                ((cornerHullCertificate n).vertices.get index)) =
            ∑ index : Fin (cornerHullCertificate n).vertices.length,
              weight parameter (cornerIndexEquiv n index) •
                cornerPoint base direction (cornerIndexEquiv n index) := by
          apply Finset.sum_congr rfl
          intro index _
          rw [cornerHullCertificate_get, hPoint]
        _ = ∑ corner : Corner n,
              weight parameter corner • cornerPoint base direction corner :=
          Equiv.sum_comp (cornerIndexEquiv n)
            (fun corner =>
              weight parameter corner • cornerPoint base direction corner)
    _ = base + ∑ index, (parameter index : ℝ) • direction index :=
      weightedCornerPoint_eq_affine base direction parameter

end NormalizedUnitBox

end Verification

end LeanPolar
