module

public import LeanPolar.Verification.ComplexIntervalLDLHChecker
public meta import LeanPolar.Verification.ComplexIntervalLDLHChecker

/-!
# Retained generated replay for complex interval `LDLᴴ`

The accepted fixture has a genuinely nonzero imaginary off-diagonal interval.
The negative fixtures exercise stale metadata, changed target bits, an invalid
permutation and the explicitly rejected zero-dimensional case.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder
open Verification

set_option maxRecDepth 100000

def binary64LDLHMatrixFromFlat {m n : Nat} (values : Array Nat) :
    Matrix (Fin m) (Fin n) Nat :=
  fun i j => values[i.val * n + j.val]!

def rationalComplexSchurVectorFromFlat {n : Nat}
    (values : Array RationalComplexInterval) :
    SchurIndex n → RationalComplexInterval :=
  fun i => (values[(schurIndexRank i).val]?).getD
    { re := RationalInterval.point 0, im := RationalInterval.point 0 }

def rationalComplexSchurMatrixFromFlat {n : Nat}
    (values : Array RationalComplexInterval) :
    RationalComplexMatrixBox (SchurIndex n) :=
  fun i j =>
    (values[(schurIndexRank i).val * n + (schurIndexRank j).val]?).getD
      { re := RationalInterval.point 0, im := RationalInterval.point 0 }

def generatedComplexLDLH2PermutationValues : Array (Fin 2) := #[0, 1]
def generatedComplexLDLH2InversePermutationValues : Array (Fin 2) := #[0, 1]

def generatedComplexLDLH2 : ComplexIntervalLDLHCertificate 2 := {
  sourceHash := "820e00640c50ce8a0ac9216caa5e10207b0ff8914e856d6ba463cb7a1b5adf7c"
  data := {
    targetReLowerBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[4611640982431114199, 4597995075560181596, 4597995075560181596, 4607092346807469998]
    targetReUpperBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[4611708536425524756, 4598265291537823826, 4598265291537823826, 4607227454796291113]
    targetImLowerBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[0, 4591726064878881866, 13815386332109809386, 0]
    targetImUpperBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[0, 4592014295255033578, 13815098101733657674, 0]
    witnessReBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[4611686018427387904, 4598175219545276416, 4598175219545276416, 4607182418800017408]
    witnessImBits := binary64LDLHMatrixFromFlat (m := 2) (n := 2) #[0, 4591870180066957722, 13815242216921733530, 0]
  }
  permutation := fun i =>
    generatedComplexLDLH2PermutationValues[(schurIndexRank i).val]!
  inversePermutation := fun i =>
    finToSchurIndex generatedComplexLDLH2InversePermutationValues[i.val]!
  trace := ComplexIntervalLDLHTrace.step
      { lower := ((8962163258467287 : ℚ) / (4503599627370496 : ℚ)), upper := ((1131529406376837 : ℚ) / (562949953421312 : ℚ)) }
      (rationalComplexSchurVectorFromFlat (n := 1) #[{ re := { lower := ((56583687625937 : ℚ) / (464217192359728 : ℚ)), upper := ((2296835809958953 : ℚ) / (17924326516934574 : ℚ)) }, im := { lower := ((-1224979098644775 : ℚ) / (23899102022579432 : ℚ)), upper := ((-3530822107858469 : ℚ) / (72417882008117568 : ℚ)) } }])
      (rationalComplexSchurMatrixFromFlat (n := 1) #[{ re := { lower := ((918039016263279965103478243716205053363441947993 : ℚ) / (964615438999018099119176427269702932925528408064 : ℚ)), upper := ((7681534302125354316081671671831331576419373615003 : ℚ) / (7872817019974106169936939752075596579246511751168 : ℚ)) }, im := { lower := (0 : ℚ), upper := (0 : ℚ) } }])
      (ComplexIntervalLDLHTrace.step
      { lower := ((918039016263279965103478243716205053363441947993 : ℚ) / (964615438999018099119176427269702932925528408064 : ℚ)), upper := ((7681534302125354316081671671831331576419373615003 : ℚ) / (7872817019974106169936939752075596579246511751168 : ℚ)) }
      (rationalComplexSchurVectorFromFlat (n := 0) #[])
      (rationalComplexSchurMatrixFromFlat (n := 0) #[])
      (.nil))
  producerVersion := "leanpolar/proof-trace-complex-recursive-schur-0.2.0"
  inputArtifactHash := "cb9d5c09428d483681805088f5e4c3447ae68baa569132575a8c25277cb12d46"
  producerArtifactHash := "8af9e6e09e3b98be23bdb4b610681b8c6f547084109b95662d898471e2fdb962"
  producerArithmetic := "ieee754-complex-rectangles-exact-rational-recursive-schur-v2"
}

example :
    ComplexIntervalLDLHCertificateChecker.check generatedComplexLDLH2 = true := by
  native_decide

example :
    (∃ state,
      HermitianComplexMatrixInBox state generatedComplexLDLH2.data.targetBox) ∧
      ∀ state,
        HermitianComplexMatrixInBox state generatedComplexLDLH2.data.targetBox →
          state.PosSemidef := by
  exact ComplexIntervalLDLHCertificateChecker.check_nonempty_and_all_posSemidef
    (certificate := generatedComplexLDLH2) (by native_decide)

def generatedComplexLDLH2Stale : ComplexIntervalLDLHCertificate 2 :=
  { generatedComplexLDLH2 with
    sourceHash := "0000000000000000000000000000000000000000000000000000000000000000" }

example :
    ComplexIntervalLDLHCertificateChecker.check generatedComplexLDLH2Stale = false := by
  native_decide

def generatedComplexLDLH2Tampered : ComplexIntervalLDLHCertificate 2 :=
  { generatedComplexLDLH2 with
    data := { generatedComplexLDLH2.data with
      targetReLowerBits := generatedComplexLDLH2.data.targetReUpperBits } }

example :
    ComplexIntervalLDLHCertificateChecker.check generatedComplexLDLH2Tampered = false := by
  native_decide

def generatedComplexLDLH2BadPermutation : ComplexIntervalLDLHCertificate 2 :=
  { generatedComplexLDLH2 with permutation := fun _ => 0 }

example :
    ComplexIntervalLDLHCertificateChecker.check
      generatedComplexLDLH2BadPermutation = false := by
  native_decide

def emptyBinary64LDLHMatrix : Matrix (Fin 0) (Fin 0) Nat :=
  fun i => Fin.elim0 i

def generatedComplexLDLHZeroDim : ComplexIntervalLDLHCertificate 0 := {
  sourceHash := expectedComplexIntervalLDLHSourceHash
  data := {
    targetReLowerBits := emptyBinary64LDLHMatrix
    targetReUpperBits := emptyBinary64LDLHMatrix
    targetImLowerBits := emptyBinary64LDLHMatrix
    targetImUpperBits := emptyBinary64LDLHMatrix
    witnessReBits := emptyBinary64LDLHMatrix
    witnessImBits := emptyBinary64LDLHMatrix
  }
  permutation := fun i => nomatch i
  inversePermutation := fun i => Fin.elim0 i
  trace := .nil
  producerVersion := "leanpolar/proof-trace-complex-recursive-schur-0.2.0"
  inputArtifactHash := "cb9d5c09428d483681805088f5e4c3447ae68baa569132575a8c25277cb12d46"
  producerArtifactHash := "aff54779db9b949eaf00ea0e0913d908e2f81a7ce8f91aa639eb83978686ca9a"
  producerArithmetic := expectedComplexIntervalLDLHArithmetic
}

example :
    ComplexIntervalLDLHCertificateChecker.check generatedComplexLDLHZeroDim = false := by
  native_decide

end LeanPolar
