module

public import LeanPolar.Mueller.PhysicalityLayers

/-! Regression checks for the named Mueller physicality layers. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example (M : MuellerMatrix) :
    CovarianceRepresentable M ↔ M.CovarianceAdmissible := by
  exact covarianceRepresentable_iff_covarianceAdmissible M

example {M : MuellerMatrix} (hM : FiniteOperationallyPhysical M) :
    CovarianceRepresentable M := by
  exact finiteOperationallyPhysical_implies_covarianceRepresentable hM

end Examples
end LeanPolar
