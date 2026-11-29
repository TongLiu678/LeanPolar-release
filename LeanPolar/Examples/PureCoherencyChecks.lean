module

public import LeanPolar.Jones.PureCoherency

/-!
# Regression checks for the pure-coherency inverse representation

These named checks pin the intended converse to the existing Jones outer-product
construction.  A positive-semidefinite `2 × 2` coherency matrix on the
zero-determinant boundary must have a Jones-vector factor; a nonzero matrix must
have a nonzero factor.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace PureCoherencyChecks

theorem psd_det_zero_has_jones_factor
    (C : Coherency) (hC : C.PosSemidef) (hdet : Matrix.det C = 0) :
    ∃ ψ : JonesVec, ψ.toCoherency = C :=
  JonesVec.exists_toCoherency_eq_of_posSemidef_det_eq_zero C hC hdet

theorem nonzero_psd_det_zero_has_nonzero_jones_factor
    (C : Coherency) (hC : C.PosSemidef) (hdet : Matrix.det C = 0)
    (hC0 : C ≠ 0) :
    ∃ ψ : JonesVec, ψ ≠ 0 ∧ ψ.toCoherency = C :=
  JonesVec.exists_ne_zero_and_toCoherency_eq_of_posSemidef_det_eq_zero C hC hdet hC0

end PureCoherencyChecks
end LeanPolar
