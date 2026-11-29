module

import LeanPolar.Mueller.TraceNonIncreaseBridge
import Mathlib.Analysis.Matrix.Order

@[expose] public section

namespace LeanPolar
namespace Examples

open scoped ComplexOrder
open scoped MatrixOrder
open MuellerEnsemble

example {M : MuellerMatrix}
    (hM : TraceNonIncreasingCovariance M) :
    ContractiveKrausRepresentable M := by
  exact traceNonIncreasingCovariance_contractiveKrausRepresentable hM

example (M : MuellerMatrix) :
    TraceNonIncreasingCovariance M ↔
      ContractiveKrausRepresentable M := by
  exact traceNonIncreasingCovariance_iff_contractiveKrausRepresentable M

example {r : Nat} (K : KrausFamily r) :
    inputMarginal (muellerToCoherency (genericInducedMueller K)) =
      krausAdjointGram K := by
  exact inputMarginal_genericInducedMueller_eq_krausAdjointGram K

end Examples
end LeanPolar
