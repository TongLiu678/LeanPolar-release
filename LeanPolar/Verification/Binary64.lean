module

public import LeanPolar.Verification.CovarianceConeEnclosure

/-!
# Exact rational decoding of finite IEEE-754 binary64 data

This module decodes a raw 64-bit object representation into the exact rational
value represented by a finite binary64 datum.  It intentionally does not model
floating-point operations, flags, compiler behavior, BLAS, FMA, or a runtime.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

def binary64SignThreshold : ℕ := 2 ^ 63

def binary64FractionModulus : ℕ := 2 ^ 52

def binary64ExponentModulus : ℕ := 2 ^ 11

def binary64ObjectModulus : ℕ := 2 ^ 64

/-- Eleven-bit exponent field, independent of the sign bit. -/
def binary64ExponentField (bits : ℕ) : ℕ :=
  (bits / binary64FractionModulus) % binary64ExponentModulus

/-- Fifty-two-bit stored fraction field. -/
def binary64FractionField (bits : ℕ) : ℕ :=
  bits % binary64FractionModulus

/-- Raw data is one 64-bit object and is neither an infinity nor a NaN. -/
def Binary64Finite (bits : ℕ) : Prop :=
  bits < binary64ObjectModulus ∧ binary64ExponentField bits < 2047

instance (bits : ℕ) : Decidable (Binary64Finite bits) := by
  unfold Binary64Finite
  infer_instance

/-- Exact nonnegative rational magnitude represented by the exponent and
fraction fields.  For exponent zero this includes signed zero and subnormals. -/
def binary64MagnitudeRat (bits : ℕ) : ℚ :=
  let exponent := binary64ExponentField bits
  let fraction := binary64FractionField bits
  if exponent = 0 then
    (fraction : ℚ) / (2 : ℚ) ^ 1074
  else
    let significand := binary64FractionModulus + fraction
    if 1075 ≤ exponent then
      (significand : ℚ) * (2 : ℚ) ^ (exponent - 1075)
    else
      (significand : ℚ) / (2 : ℚ) ^ (1075 - exponent)

/-- Exact rational represented by a raw finite binary64 object.  The function
is total, while certificate validity separately requires `Binary64Finite`. -/
def binary64ToRat (bits : ℕ) : ℚ :=
  if binary64SignThreshold ≤ bits then
    -binary64MagnitudeRat bits
  else
    binary64MagnitudeRat bits

/-- Every entry in a raw-binary64 matrix is finite. -/
def Binary64MatrixFinite {m n : Type} (bits : Matrix m n ℕ) : Prop :=
  ∀ i j, Binary64Finite (bits i j)

instance {m n : Type} [Fintype m] [Fintype n]
    (bits : Matrix m n ℕ) : Decidable (Binary64MatrixFinite bits) := by
  unfold Binary64MatrixFinite
  infer_instance

/-- Entrywise exact-rational decoding. -/
def binary64MatrixToRat {m n : Type}
    (bits : Matrix m n ℕ) : Matrix m n ℚ :=
  fun i j => binary64ToRat (bits i j)

end Verification

end LeanPolar
