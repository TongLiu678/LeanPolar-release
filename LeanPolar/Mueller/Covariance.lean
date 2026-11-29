module

public import LeanPolar.Mueller.Basic

/-!
# Mueller covariance-admissibility cone

This file assigns one deliberately narrow meaning to a positive-semidefinite
Mueller covariance matrix.  `CovarianceAdmissible M` means exactly that the
convention-fixed matrix `muellerToCoherency M` is positive semidefinite.

It does **not** state passivity, a gain bound, reciprocity, realizability by a
specified device stack, or validity of any laboratory calibration model.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace MuellerMatrix

/-- Narrow covariance criterion induced by the fixed Mueller coordinate map. -/
def CovarianceAdmissible (M : MuellerMatrix) : Prop :=
  (muellerToCoherency M).PosSemidef

end MuellerMatrix

/-- The preimage of the four-dimensional Hermitian PSD cone under the
convention-fixed real-linear Mueller covariance map. -/
noncomputable def muellerCovarianceAdmissibleCone : ConvexCone ℝ MuellerMatrix :=
  hermitianPSDCone4.comap muellerToCoherencyLinear

@[simp]
theorem mem_muellerCovarianceAdmissibleCone {M : MuellerMatrix} :
    M ∈ muellerCovarianceAdmissibleCone ↔ M.CovarianceAdmissible := Iff.rfl

/-- Covariance admissibility is exactly PSD membership after applying the
fixed coordinate map.  This theorem intentionally contains no stronger
optical-system claim. -/
theorem covarianceAdmissible_iff_coherency_mem {M : MuellerMatrix} :
    M.CovarianceAdmissible ↔
      muellerToCoherencyLinear M ∈ hermitianPSDCone4 := Iff.rfl

end LeanPolar
