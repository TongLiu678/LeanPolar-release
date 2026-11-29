module

public import LeanPolar.Mueller.CompletePositivity
import Mathlib.Analysis.Matrix.Order

/-!
# Regression checks for the finite Kraus/CP interface

These checks intentionally expose the exact claim boundary: all auxiliary
dimensions preserve PSD under the finite Jones Kraus construction.  They do
not rename that result as passivity or full laboratory Mueller physicality.
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open scoped ComplexOrder

open MuellerEnsemble

example (K : JonesEnsemble) : KrausCompletelyPositive K := by
  exact finiteJonesEnsemble_krausCompletelyPositive K

example (K : JonesEnsemble) :
    (krausExtension K 0
      (0 : Matrix (Fin 2 × Fin 0) (Fin 2 × Fin 0) ℂ)).PosSemidef := by
  exact finiteJonesEnsemble_krausCompletelyPositive_zero K

end Examples
end LeanPolar
