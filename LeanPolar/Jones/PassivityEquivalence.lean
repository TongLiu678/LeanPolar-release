module

public import LeanPolar.Jones.Energy

/-!
# Structural and operational passivity coincide for a Jones element

`JonesMat.IsPassive` is the matrix inequality
`I - JᴴJ ⪰ 0`, while `IsIntensityNonincreasing` is the observable
quadratic-form inequality on every Jones input.  The forward implication was
already available; this file supplies the converse through the finite-matrix
PSD characterization.  This is an algebraic Jones result, not a claim about
Poynting flux or a laboratory power calibration.
-/

@[expose] public section

namespace LeanPolar
namespace JonesMat

open scoped ComplexOrder

theorem isPassive_iff_isIntensityNonincreasing (J : JonesMat) :
    IsPassive J ↔ IsIntensityNonincreasing J := by
  constructor
  · exact IsPassive.isIntensityNonincreasing
  · intro hJ
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self J))
    intro psi
    rw [passiveDefect_quadraticForm]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hJ psi))

end JonesMat
end LeanPolar
