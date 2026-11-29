module

public import LeanPolar.Verification.Binary64GramWitnessChecker
public import LeanPolar.Verification.GramDiagonalChecker
public meta import LeanPolar.Verification.Binary64GramWitnessChecker
public meta import LeanPolar.Verification.GramDiagonalChecker

/-! # Finite binary64 witness acceptance, non-vacuity and rejection checks -/

@[expose] public section

namespace LeanPolar

open Verification

example : binary64ToRat 0 = 0 := by native_decide

example : binary64ToRat 9223372036854775808 = 0 := by native_decide

example : binary64ToRat 4607182418800017408 = 1 := by native_decide

example : binary64ToRat 13830554455654793216 = -1 := by native_decide

example : binary64ToRat 1 = (1 : ℚ) / (2 : ℚ) ^ 1074 := by native_decide

example : ¬ Binary64Finite 9218868437227405312 := by native_decide

/-- Raw factor fields were produced by a bounded NumPy Cholesky smoke run.  The
formal result depends only on these serialized fields and exact checking. -/
def finiteWitnessN3 : Binary64GramWitnessCertificate 3 3 := {
  sourceHash := expectedBinary64GramWitnessSourceHash
  data := {
    centerBits := !![
      4609434218613702656, 4607182418800017408, 4607182418800017408;
      4607182418800017408, 4609434218613702656, 4607182418800017408;
      4607182418800017408, 4607182418800017408, 4609434218613702656
    ]
    radiusBits := !![
      4580160821035794432, 4562146422526312448, 4562146422526312448;
      4562146422526312448, 4580160821035794432, 4562146422526312448;
      4562146422526312448, 4562146422526312448, 4580160821035794432
    ]
    targetLowerBits := !![
      4609363849869524991, 4607173622706995199, 4607173622706995199;
      4607173622706995199, 4609363849869524991, 4607173622706995199;
      4607173622706995199, 4607173622706995199, 4609363849869524991
    ]
    targetUpperBits := !![
      4609504587357880321, 4607186816846528513, 4607186816846528513;
      4607186816846528513, 4609504587357880321, 4607186816846528513;
      4607186816846528513, 4607186816846528513, 4609504587357880321
    ]
    factorBits := !![
      4608063752550156771, 0, 0;
      4605708241100700306, 4605872207018723283, 0;
      4605708241100700306, 4600007403818878392, 4605190066425746617
    ]
  }
  producerVersion := "leanpolar/numpy-cholesky-witness-0.1.0"
  solverVersion := "numpy-2.3.5/numpy.linalg.cholesky(center-alpha*I)"
  inputArtifactHash :=
    "fb17533f4db1b390d004f0ea4d18472342c8630dcb64797ad1cbbedf8da9f81c"
  solverArtifactHash :=
    "b760d7647a92564e1e03e7f4ff52eddcd66d4096023602d49a23d640752afd2f"
  producerArithmetic := expectedBinary64GramWitnessArithmetic
}

example : Binary64GramWitnessCertificateChecker.check finiteWitnessN3 = true := by
  native_decide

example :
    ∃ state, SymmetricRealMatrixInBox state finiteWitnessN3.data.targetBox := by
  exact Binary64GramWitnessCertificateChecker.check_nonempty (by native_decide)

example :
    ∃ left right,
      SymmetricRealMatrixInBox left finiteWitnessN3.data.targetBox ∧
      SymmetricRealMatrixInBox right finiteWitnessN3.data.targetBox ∧
      left ≠ right := by
  exact Binary64GramWitnessCertificateChecker.check_nonsingleton (by native_decide)

/-- The same target is outside direct row-diagonal-dominance coverage. -/
example : ¬ SymmetricDiagonalDominanceBoxSafe finiteWitnessN3.data.targetBox := by
  native_decide

/-- Task 11.3A also rejects because its off-diagonal target intervals must be
fixed Gram points. -/
def finiteWitnessProjectedTask11_3A : GramDiagonalCertificate 3 3 := {
  sourceHash := expectedGramDiagonalCertificateSourceHash
  box := finiteWitnessN3.data.targetBox
  factor := finiteWitnessN3.data.factor
  producerVersion := "leanpolar/task11.4-old-schema-regression"
}

example :
    GramDiagonalCertificateChecker.check finiteWitnessProjectedTask11_3A = false := by
  native_decide

def finiteWitnessStaleSource : Binary64GramWitnessCertificate 3 3 :=
  { finiteWitnessN3 with sourceHash := "stale" }

example :
    Binary64GramWitnessCertificateChecker.check finiteWitnessStaleSource = false := by
  native_decide

def finiteWitnessNonfiniteFactor : Binary64GramWitnessCertificate 3 3 :=
  { finiteWitnessN3 with
    data := { finiteWitnessN3.data with
      factorBits := !![
        9218868437227405312, 0, 0;
        4605708241100700306, 4605872207018723283, 0;
        4605708241100700306, 4600007403818878392, 4605190066425746617
      ] } }

example :
    Binary64GramWitnessCertificateChecker.check finiteWitnessNonfiniteFactor = false := by
  native_decide

def finiteWitnessInwardLower : Binary64GramWitnessCertificate 3 3 :=
  { finiteWitnessN3 with
    data := { finiteWitnessN3.data with
      targetLowerBits := !![
        4609434218613702656, 4607173622706995199, 4607173622706995199;
        4607173622706995199, 4609363849869524991, 4607173622706995199;
        4607173622706995199, 4607173622706995199, 4609363849869524991
      ] } }

example :
    Binary64GramWitnessCertificateChecker.check finiteWitnessInwardLower = false := by
  native_decide

end LeanPolar
