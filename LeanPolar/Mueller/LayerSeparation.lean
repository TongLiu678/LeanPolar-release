module

public import LeanPolar.Mueller.OperationalPhysicality
public import LeanPolar.Mueller.KrausPassivity
public import LeanPolar.Jones.Energy

/-!
# Strict separation of Mueller physicality layers

Covariance-PSD and Kraus complete positivity are algebraic closure
properties.  Passivity is an independent power bound.  This module records a
small machine-checked separation witness: a uniformly amplifying Jones family
has the covariance and finite-dimensional CP witnesses supplied by the
repository, but its Jones members are not passive.

The result is intentionally a separation at the declared Jones-family
interfaces.  It does **not** assert that the same induced Mueller matrix has
no alternative passive operational representation; that stronger statement
would require an explicit link between Mueller action and the operational
trace predicate.  Keeping this distinction visible is part of the claim
boundary.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace MuellerEnsemble

/-! ## A concrete active witness -/

/-- A Jones element that doubles both field components. -/
def activeGainTwo : JonesMat :=
  !![(2 : ℂ), 0; 0, 2]

theorem activeGainTwo_amplifies_horizontal :
    JonesVec.intensity
        (Matrix.mulVec activeGainTwo (JonesVec.linearAxis 0)) = 4 := by
  norm_num [activeGainTwo, JonesVec.linearAxis, JonesVec.intensity,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]

theorem activeGainTwo_is_not_passive :
    ¬ JonesMat.IsPassive activeGainTwo := by
  intro hpassive
  have h := hpassive.intensity_le (JonesVec.linearAxis 0)
  rw [activeGainTwo_amplifies_horizontal, JonesVec.linearAxis_intensity] at h
  norm_num at h

/-- Four copies of the active element, embedded in the finite ensemble API. -/
def activeGainEnsemble : JonesEnsemble := fun _ => activeGainTwo

theorem activeGainEnsemble_is_not_passive :
    ¬ IsPassiveEnsemble activeGainEnsemble := by
  intro hpassive
  exact activeGainTwo_is_not_passive (hpassive 0)

/-! The same witness is also excluded by the aggregate contraction law.  This
is a deliberately action-level statement: the four-copy family amplifies the
horizontal input, so it cannot satisfy the contractive Kraus hypothesis.
It does not claim that an induced Mueller matrix has no other operational
representation. -/

theorem activeGainEnsemble_is_not_contractive :
    ¬ KrausContraction activeGainEnsemble := by
  intro hcontractive
  have hbound := krausContraction_intensity_le
    activeGainEnsemble (JonesVec.linearAxis 0) hcontractive
  norm_num [krausIntensity, activeGainEnsemble, activeGainTwo,
    JonesVec.linearAxis, JonesVec.intensity, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Complex.normSq_apply] at hbound

/-! ## Strict non-implication witnesses -/

/-- Complete positivity does not imply passivity of the Jones family. -/
theorem cp_does_not_imply_passivity_at_jones_layer :
    ∃ K : JonesEnsemble,
      KrausCompletelyPositive K ∧ ¬ IsPassiveEnsemble K := by
  refine ⟨activeGainEnsemble,
    finiteJonesEnsemble_krausCompletelyPositive activeGainEnsemble, ?_⟩
  exact activeGainEnsemble_is_not_passive

/-- Covariance-PSD admissibility does not imply passivity of the Jones family. -/
theorem covariance_does_not_imply_passivity_at_jones_layer :
    ∃ K : JonesEnsemble,
      (inducedMueller K).CovarianceAdmissible ∧ ¬ IsPassiveEnsemble K := by
  refine ⟨activeGainEnsemble,
    inducedMueller_covarianceAdmissible activeGainEnsemble, ?_⟩
  exact activeGainEnsemble_is_not_passive

end MuellerEnsemble

end LeanPolar
