module

public import LeanPolar.Mueller.Ensemble
import Mathlib.Analysis.Matrix.Order

/-!
# Regression checks for the finite Jones-ensemble bridge

These examples keep the intended scope visible at the executable boundary:
the ensemble is a non-coherent sum of deterministic Jones actions, and the
checked conclusion is only covariance-PSD admissibility.
-/

@[expose] public section

namespace LeanPolar

namespace Examples

open scoped MatrixOrder
open MuellerEnsemble

example (J₀ J₁ : JonesMat) :
    (MuellerEnsemble.inducedMueller (twoJonesEnsemble J₀ J₁)).CovarianceAdmissible := by
  exact twoJonesEnsemble_covarianceAdmissible J₀ J₁

example (K : JonesEnsemble) :
    (MuellerEnsemble.inducedMueller K).CovarianceAdmissible := by
  exact MuellerEnsemble.inducedMueller_covarianceAdmissible K

example (M : MuellerMatrix) (V : Matrix (Fin 4) (Fin 4) ℂ)
    (hfactor :
      muellerToCoherency M =
        (1 / 2 : ℝ) • (V * V.conjTranspose)) :
    ∃ K : JonesEnsemble, MuellerEnsemble.inducedMueller K = M := by
  exact MuellerEnsemble.exists_ensemble_of_covariance_factor M V hfactor

example (M : MuellerMatrix) (hM : M.CovarianceAdmissible) :
    ∃ K : JonesEnsemble, MuellerEnsemble.inducedMueller K = M := by
  exact MuellerEnsemble.exists_ensemble_of_covarianceAdmissible M hM

end Examples

end LeanPolar
