module

public import LeanPolar.Verification.GramDiagonalChecker
public meta import LeanPolar.Verification.GramDiagonalChecker

/-! # Executable checks for Gram plus diagonal-residual certificates -/

@[expose] public section

namespace LeanPolar

open Verification

def gramDiagonalInterval (gram : ℚ) : RationalInterval :=
  rationalCenteredInterval (gram + 3 / 20) (1 / 20)

/-- Rank-one all-ones factor. -/
def rankOneGramFactor3 : RationalGramFactor (Fin 3) (Fin 1) := !![
  (1 : ℚ);
  1;
  1
]

/-- Strongly correlated non-point box.  Every off-diagonal entry is one and
each diagonal ranges from `11/10` to `6/5`. -/
def rankOneGramBox3 : RationalCovarianceBox3 := !![
  gramDiagonalInterval 1, RationalInterval.point 1, RationalInterval.point 1;
  RationalInterval.point 1, gramDiagonalInterval 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, gramDiagonalInterval 1
]

def rankOneGramCertificate3 : GramDiagonalCertificate 3 1 := {
  sourceHash := expectedGramDiagonalCertificateSourceHash
  box := rankOneGramBox3
  factor := rankOneGramFactor3
  producerVersion := "leanpolar-reference/gram-diagonal-example-0.1.0"
}

/-- The old `3 x 3` diagonal-dominance checker rejects this correlated box. -/
example : ConeEnclosureChecker.check covarianceBoxDecision3 rankOneGramBox3 = false := by
  native_decide

/-- The Gram-diagonal checker accepts the same target box. -/
example : GramDiagonalCertificateChecker.check rankOneGramCertificate3 = true := by
  native_decide

example : ∃ left right,
    RealMatrixInBox left rankOneGramBox3 ∧
    RealMatrixInBox right rankOneGramBox3 ∧ left ≠ right :=
  GramDiagonalCertificateChecker.check_nonsingleton
    (certificate := rankOneGramCertificate3) (by native_decide)

example {state : Matrix (Fin 3) (Fin 3) ℝ}
    (hState : RealMatrixInBox state rankOneGramBox3) : state.PosSemidef :=
  GramDiagonalCertificateChecker.check_posSemidef
    (certificate := rankOneGramCertificate3) (by native_decide) hState

/-- A rational rank-two factor in dimension four. -/
def rankTwoGramFactor4 : RationalGramFactor (Fin 4) (Fin 2) := !![
  (1 : ℚ), 0;
  1, 1 / 2;
  1, -(1 / 2);
  1, 1
]

def rankTwoGramBox4 : RationalMatrixBox (Fin 4) := !![
  gramDiagonalInterval 1,
    RationalInterval.point 1,
    RationalInterval.point 1,
    RationalInterval.point 1;
  RationalInterval.point 1,
    gramDiagonalInterval (5 / 4),
    RationalInterval.point (3 / 4),
    RationalInterval.point (3 / 2);
  RationalInterval.point 1,
    RationalInterval.point (3 / 4),
    gramDiagonalInterval (5 / 4),
    RationalInterval.point (1 / 2);
  RationalInterval.point 1,
    RationalInterval.point (3 / 2),
    RationalInterval.point (1 / 2),
    gramDiagonalInterval 2
]

def rankTwoGramCertificate4 : GramDiagonalCertificate 4 2 := {
  sourceHash := expectedGramDiagonalCertificateSourceHash
  box := rankTwoGramBox4
  factor := rankTwoGramFactor4
  producerVersion := "leanpolar-reference/gram-diagonal-example-0.1.0"
}

example : GramDiagonalCertificateChecker.check rankTwoGramCertificate4 = true := by
  native_decide

example {state : Matrix (Fin 4) (Fin 4) ℝ}
    (hState : RealMatrixInBox state rankTwoGramBox4) : state.PosSemidef :=
  GramDiagonalCertificateChecker.check_posSemidef
    (certificate := rankTwoGramCertificate4) (by native_decide) hState

def staleGramDiagonalCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with sourceHash := "stale" }

def emptyProducerGramDiagonalCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with producerVersion := "" }

def pointOnlyGramBox3 : RationalCovarianceBox3 := !![
  RationalInterval.point 1, RationalInterval.point 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, RationalInterval.point 1
]

def pointOnlyGramDiagonalCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with box := pointOnlyGramBox3 }

def tamperedOffDiagonalGramBox3 : RationalCovarianceBox3 := !![
  gramDiagonalInterval 1, RationalInterval.point (9 / 10), RationalInterval.point 1;
  RationalInterval.point 1, gramDiagonalInterval 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, gramDiagonalInterval 1
]

def tamperedOffDiagonalGramCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with box := tamperedOffDiagonalGramBox3 }

def tamperedGramFactor3 : RationalGramFactor (Fin 3) (Fin 1) := !![
  (2 : ℚ);
  1;
  1
]

def tamperedFactorGramCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with factor := tamperedGramFactor3 }

def uncertainOffDiagonalGramBox3 : RationalCovarianceBox3 := !![
  gramDiagonalInterval 1, rationalCenteredInterval 1 (1 / 100), RationalInterval.point 1;
  rationalCenteredInterval 1 (1 / 100), gramDiagonalInterval 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, gramDiagonalInterval 1
]

def uncertainOffDiagonalGramCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with box := uncertainOffDiagonalGramBox3 }

def insufficientDiagonalGramBox3 : RationalCovarianceBox3 := !![
  rationalCenteredInterval (9 / 10) (1 / 20),
    RationalInterval.point 1, RationalInterval.point 1;
  RationalInterval.point 1, gramDiagonalInterval 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, gramDiagonalInterval 1
]

def insufficientDiagonalGramCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with box := insufficientDiagonalGramBox3 }

def reversedDiagonalGramBox3 : RationalCovarianceBox3 := !![
  { lower := (6 / 5 : ℚ), upper := 11 / 10 },
    RationalInterval.point 1, RationalInterval.point 1;
  RationalInterval.point 1, gramDiagonalInterval 1, RationalInterval.point 1;
  RationalInterval.point 1, RationalInterval.point 1, gramDiagonalInterval 1
]

def reversedDiagonalGramCertificate3 : GramDiagonalCertificate 3 1 :=
  { rankOneGramCertificate3 with box := reversedDiagonalGramBox3 }

example : GramDiagonalCertificateChecker.check staleGramDiagonalCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    emptyProducerGramDiagonalCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    pointOnlyGramDiagonalCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    tamperedOffDiagonalGramCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    tamperedFactorGramCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    uncertainOffDiagonalGramCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    insufficientDiagonalGramCertificate3 = false := by
  native_decide

example : GramDiagonalCertificateChecker.check
    reversedDiagonalGramCertificate3 = false := by
  native_decide

end LeanPolar
