module

public import LeanPolar.Verification.RealIntervalLDLTChecker
public meta import LeanPolar.Verification.RealIntervalLDLTChecker

@[expose] public section

namespace LeanPolar

open Verification

set_option maxRecDepth 100000

def binary64LDLTMatrixFromFlat {m n : Nat} (values : Array Nat) :
    Matrix (Fin m) (Fin n) Nat :=
  fun i j => values[i.val * n + j.val]!

def rationalIntervalSchurVectorFromFlat {n : Nat}
    (values : Array RationalInterval) : SchurIndex n → RationalInterval :=
  fun i => (values[(schurIndexRank i).val]?).getD (RationalInterval.point 0)

def rationalIntervalSchurMatrixFromFlat {n : Nat}
    (values : Array RationalInterval) : RationalMatrixBox (SchurIndex n) :=
  fun i j =>
    (values[(schurIndexRank i).val * n + (schurIndexRank j).val]?).getD
      (RationalInterval.point 0)

def generatedLDLT2PermutationValues : Array (Fin 2) := #[0, 1]

def generatedLDLT2InversePermutationValues : Array (Fin 2) := #[0, 1]

def generatedLDLT2 : RealIntervalLDLTCertificate 2 := {
  sourceHash := "e4cd7a6e41fd93b8496a49e2ab21bda3b6d492c03fb7cd5766733bc10def26bb"
  data := {
    targetLowerBits := binary64LDLTMatrixFromFlat
      (m := 2)
      (n := 2)
      #[4611640982431114199, 4597995075560181596, 4597995075560181596,
        4607092346807469998]
    targetUpperBits := binary64LDLTMatrixFromFlat
      (m := 2)
      (n := 2)
      #[4611708536425524756, 4598265291537823826, 4598265291537823826,
        4607227454796291113]
    witnessBits := binary64LDLTMatrixFromFlat
      (m := 2) (n := 2)
      #[4611640982431114199, 4597995075560181596, 4597995075560181596,
        4607092346807469998]
  }
  permutation := fun i => generatedLDLT2PermutationValues[(schurIndexRank i).val]!
  inversePermutation := fun i =>
    finToSchurIndex generatedLDLT2InversePermutationValues[i.val]!
  trace := RealIntervalLDLTTrace.step
      { lower := ((8962163258467287 : ℚ) / (4503599627370496 : ℚ)),
        upper := ((1131529406376837 : ℚ) / (562949953421312 : ℚ)) }
      (rationalIntervalSchurVectorFromFlat (n := 1) #[
        { lower := ((56583687625937 : ℚ) / (464217192359728 : ℚ)),
          upper := ((2296835809958953 : ℚ) / (17924326516934574 : ℚ)) }
      ])
      (rationalIntervalSchurMatrixFromFlat (n := 1) #[
        { lower :=
            ((115391605797491856809008055253832253524972664671 : ℚ) /
              (120576929874877262389897053408712866615691051008 : ℚ)),
          upper :=
            ((951525786888004349511005503952566522675476681 : ℚ) /
              (970514918635861214242719397445216540834136064 : ℚ)) }
      ])
      (RealIntervalLDLTTrace.step
        { lower :=
            ((115391605797491856809008055253832253524972664671 : ℚ) /
              (120576929874877262389897053408712866615691051008 : ℚ)),
          upper :=
            ((951525786888004349511005503952566522675476681 : ℚ) /
              (970514918635861214242719397445216540834136064 : ℚ)) }
        (rationalIntervalSchurVectorFromFlat (n := 0) #[])
        (rationalIntervalSchurMatrixFromFlat (n := 0) #[])
        (.nil))
  producerVersion := "leanpolar/proof-trace-recursive-schur-0.2.0"
  inputArtifactHash := "f62b61455d3c785af2422eb4fa6efeff613c9eeef37bcd23e502a47704a98151"
  producerArtifactHash := "e7e1243af92f73303bb3625b9d5309b42ad3b9eeb34e48d000581f6927e70158"
  producerArithmetic := "ieee754-endpoints-exact-rational-recursive-schur-v2"
}

example : RealIntervalLDLTCertificateChecker.check generatedLDLT2 = true := by
  native_decide

def generatedLDLT2Stale : RealIntervalLDLTCertificate 2 :=
  { generatedLDLT2 with
    sourceHash := "0000000000000000000000000000000000000000000000000000000000000000" }

example : RealIntervalLDLTCertificateChecker.check generatedLDLT2Stale = false := by
  native_decide

def generatedLDLT2BadPermutation : RealIntervalLDLTCertificate 2 :=
  { generatedLDLT2 with permutation := fun _ => 0 }

example :
    RealIntervalLDLTCertificateChecker.check generatedLDLT2BadPermutation = false := by
  native_decide

def tamperFirstRealIntervalLDLTPivot {n : Nat} :
    RealIntervalLDLTTrace (n + 1) → RealIntervalLDLTTrace (n + 1)
  | .step pivot multipliers schurBox tail =>
      .step { pivot with lower := pivot.lower + 1 }
        multipliers schurBox tail
  | .zeroStep pivot tailBox tail =>
      .zeroStep { pivot with lower := pivot.lower + 1 } tailBox tail

def generatedLDLT2TamperedTrace : RealIntervalLDLTCertificate 2 :=
  { generatedLDLT2 with trace := tamperFirstRealIntervalLDLTPivot generatedLDLT2.trace }

example :
    RealIntervalLDLTCertificateChecker.check generatedLDLT2TamperedTrace = false := by
  native_decide

def emptyBinary64Matrix : Matrix (Fin 0) (Fin 0) Nat :=
  fun i _ => Fin.elim0 i

def emptyRealIntervalLDLTCertificate : RealIntervalLDLTCertificate 0 := {
  sourceHash := expectedRealIntervalLDLTSourceHash
  data := {
    targetLowerBits := emptyBinary64Matrix
    targetUpperBits := emptyBinary64Matrix
    witnessBits := emptyBinary64Matrix
  }
  permutation := fun i => nomatch i
  inversePermutation := fun i => Fin.elim0 i
  trace := .nil
  producerVersion := "empty-regression"
  inputArtifactHash := "0000000000000000000000000000000000000000000000000000000000000000"
  producerArtifactHash := "0000000000000000000000000000000000000000000000000000000000000000"
  producerArithmetic := expectedRealIntervalLDLTArithmetic
}

example :
    RealIntervalLDLTCertificateChecker.check emptyRealIntervalLDLTCertificate = false := by
  native_decide

example :
    (∃ state, SymmetricRealMatrixInBox state generatedLDLT2.data.targetBox) ∧
      ∀ state, SymmetricRealMatrixInBox state generatedLDLT2.data.targetBox →
        state.PosSemidef := by
  exact RealIntervalLDLTCertificateChecker.check_nonempty_and_all_posSemidef
    (certificate := generatedLDLT2) (by native_decide)

end LeanPolar
