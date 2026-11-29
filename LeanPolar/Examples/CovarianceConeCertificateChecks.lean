module

public import LeanPolar.Verification.CovarianceChecker
public meta import LeanPolar.Verification.CovarianceChecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Executable checks for the covariance cone certificate -/

@[expose] public section

namespace LeanPolar

open Verification

/-- A non-point rational box containing correlated covariance matrices. -/
def correlatedCovarianceBox : RationalCovarianceBox3 := !![
  rationalCenteredInterval 2 (1 / 10),
    rationalCenteredInterval (1 / 5) (1 / 20),
    rationalCenteredInterval (-(1 / 10)) (1 / 20);
  rationalCenteredInterval (1 / 5) (1 / 20),
    rationalCenteredInterval (3 / 2) (1 / 10),
    rationalCenteredInterval (1 / 10) (1 / 20);
  rationalCenteredInterval (-(1 / 10)) (1 / 20),
    rationalCenteredInterval (1 / 10) (1 / 20),
    rationalCenteredInterval 1 (1 / 10)
]

/-- One symmetric correlated exact-real matrix represented by
`correlatedCovarianceBox`. -/
noncomputable def correlatedCovariance : Covariance3 := !![
  (2 : ℝ), 1 / 5, -(1 / 10);
  1 / 5, 3 / 2, 1 / 10;
  -(1 / 10), 1 / 10, 1
]

/-- An ordered box whose first row is not certified by diagonal dominance. -/
def unsafeCovarianceBox : RationalCovarianceBox3 := !![
  rationalCenteredInterval 1 (1 / 10), rationalCenteredInterval 1 (1 / 10),
    rationalCenteredInterval 0 (1 / 10);
  rationalCenteredInterval 1 (1 / 10), rationalCenteredInterval 1 (1 / 10),
    rationalCenteredInterval 0 (1 / 10);
  rationalCenteredInterval 0 (1 / 10), rationalCenteredInterval 0 (1 / 10),
    rationalCenteredInterval 1 (1 / 10)
]

/-- A box with one reversed interval, rejected before any real-state claim. -/
def malformedCovarianceBox : RationalCovarianceBox3 := !![
  ⟨3, 2⟩, rationalCenteredInterval (1 / 5) (1 / 20),
    rationalCenteredInterval (-(1 / 10)) (1 / 20);
  rationalCenteredInterval (1 / 5) (1 / 20),
    rationalCenteredInterval (3 / 2) (1 / 10),
    rationalCenteredInterval (1 / 10) (1 / 20);
  rationalCenteredInterval (-(1 / 10)) (1 / 20),
    rationalCenteredInterval (1 / 10) (1 / 20),
    rationalCenteredInterval 1 (1 / 10)
]

/-- Ordered, diagonally dominated coordinate intervals whose mirrored
off-diagonal pair cannot contain one symmetric real entry. -/
def incompatibleSymmetryBox : RationalCovarianceBox3 := !![
  rationalCenteredInterval 3 (1 / 10), rationalCenteredInterval 1 (1 / 10),
    rationalCenteredInterval 0 (1 / 10);
  rationalCenteredInterval (-1) (1 / 10), rationalCenteredInterval 3 (1 / 10),
    rationalCenteredInterval 0 (1 / 10);
  rationalCenteredInterval 0 (1 / 10), rationalCenteredInterval 0 (1 / 10),
    rationalCenteredInterval 3 (1 / 10)
]

def correlatedCovarianceCertificate : CovarianceBoxCertificate3 := {
  sourceHash := expectedCovarianceCertificateSourceHash
  box := correlatedCovarianceBox
  producerVersion := "leanpolar-reference/covariance-example-0.1.0"
}

def staleCovarianceCertificate : CovarianceBoxCertificate3 :=
  { correlatedCovarianceCertificate with sourceHash := "stale" }

example : ConeEnclosureChecker.check covarianceBoxDecision3
    correlatedCovarianceBox = true := by
  native_decide

example : ConeEnclosureChecker.check covarianceBoxDecision3
    unsafeCovarianceBox = false := by
  native_decide

example : ConeEnclosureChecker.check covarianceBoxDecision3
    malformedCovarianceBox = false := by
  native_decide

example : ConeEnclosureChecker.check covarianceBoxDecision3
    incompatibleSymmetryBox = false := by
  native_decide

example : CovarianceCertificateChecker3.check
    correlatedCovarianceCertificate = true := by
  native_decide

example : CovarianceCertificateChecker3.check
    staleCovarianceCertificate = false := by
  native_decide

example : ∃ state,
    SymmetricRealMatrixInBox state correlatedCovarianceCertificate.box :=
  CovarianceCertificateChecker3.check_nonempty (by native_decide)

theorem correlatedCovariance_in_box :
    SymmetricRealMatrixInBox correlatedCovariance correlatedCovarianceBox := by
  constructor
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [correlatedCovariance]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [correlatedCovariance, correlatedCovarianceBox,
        RationalIntervalContainsReal, rationalCenteredInterval]

theorem correlatedCovariance_posSemidef :
    correlatedCovariance.PosSemidef := by
  exact CovarianceCertificateChecker3.check_posSemidef
    (certificate := correlatedCovarianceCertificate)
    (by native_decide) correlatedCovariance_in_box

end LeanPolar
