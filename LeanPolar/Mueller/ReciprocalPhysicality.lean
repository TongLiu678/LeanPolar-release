module

public import LeanPolar.Mueller.ContractiveKrausPhysicality
public import LeanPolar.Mueller.LayerSeparation
public import LeanPolar.Jones.ParameterizedDevices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A declared reciprocal, contractive Mueller layer

This module makes the next physicality boundary explicit.  Reciprocity is
represented in a fixed same-frame Jones basis by equality of the two
off-diagonal entries.  This is a declared model interface, not a claim that
every laboratory scattering geometry can be reduced to this basis: reverse
propagation, port matching, and spatial frames must be supplied by a future
device-realization theorem.

The named Mueller predicate combines three separate obligations:

* a finite Kraus/Jones representation;
* aggregate contraction (passivity);
* reciprocity of every Jones member in the chosen frame.

Keeping these obligations separate prevents covariance-PSD or CP alone from
being advertised as complete physicality.
-/

@[expose] public section

namespace LeanPolar
namespace MuellerEnsemble

open scoped ComplexOrder

/-! ## Same-frame reciprocity interface -/

/-- Same-frame Jones reciprocity: the Jones matrix is symmetric in the chosen
polarization basis.  Reverse-port and frame changes are intentionally outside
this fixed-basis predicate. -/
def IsReciprocalJones (J : JonesMat) : Prop :=
  J.transpose = J

/-- Reciprocity for every member of an arbitrary finite Kraus family. -/
def IsReciprocalKrausFamily {r : ℕ} (K : KrausFamily r) : Prop :=
  ∀ i, IsReciprocalJones (K i)

@[simp]
theorem zero_isReciprocalJones : IsReciprocalJones (0 : JonesMat) := by
  simp [IsReciprocalJones]

theorem diagonal_isReciprocalJones (a b : ℂ) :
    IsReciprocalJones (!![a, 0; 0, b] : JonesMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [IsReciprocalJones]

theorem linearProjector_isReciprocalJones (theta : ℝ) :
    IsReciprocalJones (JonesMat.linearProjector theta) := by
  rw [JonesMat.linearProjector_eq_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [IsReciprocalJones]

theorem qwpPlus_isReciprocalJones :
    IsReciprocalJones JonesMat.qwpPlus := by
  rw [JonesMat.qwpPlus_eq_diagonal]
  exact diagonal_isReciprocalJones 1 Complex.I

theorem qwpMinus_isReciprocalJones :
    IsReciprocalJones JonesMat.qwpMinus := by
  rw [JonesMat.qwpMinus_eq_diagonal]
  exact diagonal_isReciprocalJones 1 (-Complex.I)

theorem reciprocal_mul_of_commute
    {J₁ J₂ : JonesMat}
    (h₁ : IsReciprocalJones J₁)
    (h₂ : IsReciprocalJones J₂)
    (hcomm : J₁ * J₂ = J₂ * J₁) :
    IsReciprocalJones (J₂ * J₁) := by
  unfold IsReciprocalJones at h₁ h₂ ⊢
  calc
    (J₂ * J₁).transpose = J₁.transpose * J₂.transpose := by
      rw [Matrix.transpose_mul]
    _ = J₁ * J₂ := by rw [h₁, h₂]
    _ = J₂ * J₁ := hcomm

/-! ## The combined physicality predicate -/

/-- A finite-Kraus Mueller representation with aggregate passivity and
same-frame reciprocity. -/
def ReciprocalContractiveKrausRepresentable (M : MuellerMatrix) : Prop :=
  ∃ (r : ℕ) (K : KrausFamily r),
    genericInducedMueller K = M ∧
      KrausContraction K ∧ IsReciprocalKrausFamily K

theorem ReciprocalContractiveKrausRepresentable.contractive
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M) :
    ContractiveKrausRepresentable M := by
  rcases hM with ⟨r, K, hrepresentation, hcontractive, _⟩
  exact ⟨r, K, hrepresentation, hcontractive⟩

theorem ReciprocalContractiveKrausRepresentable.covarianceAdmissible
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M) :
    M.CovarianceAdmissible :=
  hM.contractive.covarianceAdmissible

theorem ReciprocalContractiveKrausRepresentable.completelyPositive
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r), GeneralKrausCompletelyPositive K :=
  hM.contractive.completelyPositive

theorem ReciprocalContractiveKrausRepresentable.trace_nonincreasing
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M)
    (C : Coherency) (hC : C.PosSemidef) :
    coherencyIntensity ((M.act C.toStokes).toCoherency) ≤
      coherencyIntensity C :=
  hM.contractive.trace_nonincreasing C hC

theorem ReciprocalContractiveKrausRepresentable.act_s0_le
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M)
    (s : Stokes) (hs : s.Physical) :
    (M.act s).s0 ≤ s.s0 :=
  hM.contractive.act_s0_le s hs

theorem ReciprocalContractiveKrausRepresentable.reciprocal
    {M : MuellerMatrix}
    (hM : ReciprocalContractiveKrausRepresentable M) :
    ∃ (r : ℕ) (K : KrausFamily r), IsReciprocalKrausFamily K := by
  rcases hM with ⟨r, K, _, _, hreciprocal⟩
  exact ⟨r, K, hreciprocal⟩

/-! ## Boundary regression: reciprocity does not imply passivity -/

theorem activeGainEnsemble_is_reciprocal :
    IsReciprocalKrausFamily activeGainEnsemble := by
  intro i
  change IsReciprocalJones activeGainTwo
  exact diagonal_isReciprocalJones 2 2

theorem reciprocal_does_not_imply_contraction_at_jones_layer :
    ∃ K : JonesEnsemble,
      IsReciprocalKrausFamily K ∧ ¬ KrausContraction K := by
  exact ⟨activeGainEnsemble, activeGainEnsemble_is_reciprocal,
    activeGainEnsemble_is_not_contractive⟩

end MuellerEnsemble
end LeanPolar
