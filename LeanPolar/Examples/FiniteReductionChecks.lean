module

public import LeanPolar.Mueller.FiniteReduction

/-!
# Compile-time checks for arbitrary-family four-term reduction
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MuellerEnsemble

example {r : ℕ} (K : KrausFamily r) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = genericInducedMueller K := by
  exact genericInducedMueller_four_term_reduction K

example {r : ℕ} (K : KrausFamily r) (s : Stokes) :
    ∃ K4 : KrausFamily 4,
      genericInducedMueller K4 = genericInducedMueller K ∧
        krausAct K4 s.toCoherency = krausAct K s.toCoherency := by
  exact genericInducedMueller_four_term_reduction_act_toCoherency K s

example {r : ℕ} (K : KrausFamily r) :
    MuellerEnsemble.inducedMueller
        (CovarianceFactorWitness.ofKrausFamily K).toEnsemble =
      genericInducedMueller K := by
  exact CovarianceFactorWitness.ofKrausFamily_reconstructs K

end Examples
end LeanPolar
