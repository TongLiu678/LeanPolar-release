module

public import LeanPolar.Verification.GramDiagonalChecker
public import LeanPolar.Verification.GramResidualChecker
public meta import LeanPolar.Verification.GramDiagonalChecker
public meta import LeanPolar.Verification.GramResidualChecker

/-! # Executable checks for Gram plus checked PSD-residual certificates -/

@[expose] public section

namespace LeanPolar

open Verification

def referenceArtifactHash : String :=
  "7d786d8e0be551e8c372414324b35ab64f540209658c2f40e77a43da9180bc26"

/-- Dimension-generic rank-one factor used only by the checked examples. -/
def residualExampleFactor (n : Nat) :
    RationalGramFactor (Fin n) (Fin 1) :=
  fun _i _p => 1

/-- Strictly diagonally-dominant residual box with genuine off-diagonal
uncertainty. -/
def residualExampleBox (n : Nat) : RationalMatrixBox (Fin n) :=
  fun i j =>
    if i = j then rationalCenteredInterval (1 / 2) (1 / 20)
    else rationalCenteredInterval 0 (1 / 100)

/-- Exact target endpoint construction used by examples.  The checker still
recomputes and verifies every endpoint. -/
def targetBoxFromResidual {n k : Type} [Fintype k]
    (factor : RationalGramFactor n k) (residual : RationalMatrixBox n) :
    RationalMatrixBox n :=
  fun i j => {
    lower := rationalGramEntry factor i j + (residual i j).lower
    upper := rationalGramEntry factor i j + (residual i j).upper
  }

def residualExampleCertificate (n : Nat) : GramResidualCertificate n 1 := {
  sourceHash := expectedGramResidualCertificateSourceHash
  box := targetBoxFromResidual (residualExampleFactor n) (residualExampleBox n)
  factor := residualExampleFactor n
  residualBox := residualExampleBox n
  producerVersion := "leanpolar-reference/gram-residual-example-0.1.0"
  producerArtifactHash := referenceArtifactHash
  producerArithmetic := expectedGramResidualProducerArithmetic
}

example : GramResidualCertificateChecker.check
    (residualExampleCertificate 3) = true := by
  native_decide

example : GramResidualCertificateChecker.check
    (residualExampleCertificate 4) = true := by
  native_decide

example : GramResidualCertificateChecker.check
    (residualExampleCertificate 8) = true := by
  native_decide

example : ∃ left right,
    SymmetricRealMatrixInBox left (residualExampleCertificate 3).box ∧
    SymmetricRealMatrixInBox right (residualExampleCertificate 3).box ∧
    left ≠ right :=
  GramResidualCertificateChecker.check_nonsingleton
    (certificate := residualExampleCertificate 3) (by native_decide)

example {state : Matrix (Fin 8) (Fin 8) ℝ}
    (hState : SymmetricRealMatrixInBox state
      (residualExampleCertificate 8).box) : state.PosSemidef :=
  GramResidualCertificateChecker.check_posSemidef
    (certificate := residualExampleCertificate 8) (by native_decide) hState

/-- The Task 11.3A schema rejects the same target because its off-diagonal
entries are no longer fixed Gram points. -/
def olderSchemaProjection3 : GramDiagonalCertificate 3 1 := {
  sourceHash := expectedGramDiagonalCertificateSourceHash
  box := (residualExampleCertificate 3).box
  factor := residualExampleFactor 3
  producerVersion := "leanpolar-reference/older-schema-projection"
}

example : GramDiagonalCertificateChecker.check olderSchemaProjection3 = false := by
  native_decide

def staleGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with sourceHash := "stale" }

def emptyProducerGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with producerVersion := "" }

def shortArtifactHashGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with producerArtifactHash := "short" }

def nonHexArtifactHashGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with
      producerArtifactHash :=
        "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz" }

def staleArithmeticGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with producerArithmetic := "stale" }

def pointDiagonalResidualBox3 : RationalMatrixBox (Fin 3) :=
  fun i j =>
    if i = j then RationalInterval.point (1 / 2)
    else rationalCenteredInterval 0 (1 / 100)

def pointDiagonalGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with
      box := targetBoxFromResidual (residualExampleFactor 3)
        pointDiagonalResidualBox3
      residualBox := pointDiagonalResidualBox3 }

def weakDiagonalResidualBox3 : RationalMatrixBox (Fin 3) :=
  fun i j =>
    if i = j then rationalCenteredInterval (1 / 100) 0
    else rationalCenteredInterval 0 (1 / 100)

def weakDiagonalGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with
      box := targetBoxFromResidual (residualExampleFactor 3)
        weakDiagonalResidualBox3
      residualBox := weakDiagonalResidualBox3 }

def incompatibleResidualBox3 : RationalMatrixBox (Fin 3) :=
  fun i j =>
    if i = j then rationalCenteredInterval (1 / 2) (1 / 20)
    else if i = 0 ∧ j = 1 then { lower := 0, upper := 1 / 100 }
    else if i = 1 ∧ j = 0 then { lower := 1 / 50, upper := 3 / 100 }
    else rationalCenteredInterval 0 (1 / 100)

def incompatibleGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with
      box := targetBoxFromResidual (residualExampleFactor 3)
        incompatibleResidualBox3
      residualBox := incompatibleResidualBox3 }

def tamperedTargetGramResidualCertificate3 : GramResidualCertificate 3 1 :=
  { residualExampleCertificate 3 with
      box := fun i j =>
        if i = 0 ∧ j = 1 then RationalInterval.point 1
        else (residualExampleCertificate 3).box i j }

example : GramResidualCertificateChecker.check
    staleGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    emptyProducerGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    shortArtifactHashGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    nonHexArtifactHashGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    staleArithmeticGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    pointDiagonalGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    weakDiagonalGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    incompatibleGramResidualCertificate3 = false := by native_decide

example : GramResidualCertificateChecker.check
    tamperedTargetGramResidualCertificate3 = false := by native_decide

end LeanPolar
