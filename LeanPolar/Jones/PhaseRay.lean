module

public import LeanPolar.Jones.RankOne

/-!
# Intensity-preserving Jones phase rays

A nonzero Jones amplitude contains two kinds of information: an overall
intensity and a global complex phase.  The pure coherency map preserves the
former and discards the latter.  This module packages that fact as a quotient:
nonzero Jones vectors modulo unit-modulus global phase are equivalent to
nonzero Jones-rank-one coherency matrices.

This is deliberately not the usual projective quotient by every nonzero
complex scalar: quotienting only by `U(1)` retains optical intensity.  A later
normalization layer can quotient intensity as well when connecting to the
Poincare sphere.
-/

@[expose] public section

namespace LeanPolar

namespace JonesVec

/-- An algebraic unit global phase.  It deliberately does not name laboratory
handedness, which additionally depends on propagation and time conventions. -/
structure UnitPhase where
  val : Complex
  unit : val * star val = 1

/-- Turn a norm-one complex scalar into an algebraic unit phase. -/
def unitPhaseOfNormEqOne (phase : Complex) (hphase : ‖phase‖ = 1) : UnitPhase where
  val := phase
  unit := by
    simpa [Complex.star_def, hphase] using (Complex.mul_conj' phase)

/-- A Jones amplitude with the zero field excluded. -/
abbrev NonzeroState := { psi : JonesVec // psi ≠ 0 }

/-- Two nonzero Jones amplitudes describe the same intensity-preserving pure
state when they differ by a unit global phase. -/
def SamePhaseRay (phi psi : NonzeroState) : Prop :=
  ∃ phase : UnitPhase, phi.1 = phase.val • psi.1

theorem samePhaseRay_refl (psi : NonzeroState) : SamePhaseRay psi psi := by
  refine ⟨⟨1, by simp⟩, ?_⟩
  simp

theorem samePhaseRay_symm {phi psi : NonzeroState}
    (h : SamePhaseRay phi psi) : SamePhaseRay psi phi := by
  rcases h with ⟨phase, hphi⟩
  have hunitSymm : star phase.val * phase.val = 1 := by
    calc
      star phase.val * phase.val = phase.val * star phase.val := mul_comm _ _
      _ = 1 := phase.unit
  refine ⟨⟨star phase.val, ?_⟩, ?_⟩
  · calc
      star phase.val * star (star phase.val) = star phase.val * phase.val := by
        rw [star_star]
      _ = 1 := hunitSymm
  · calc
      psi.1 = 1 • psi.1 := by simp
      _ = (star phase.val * phase.val) • psi.1 := by
        rw [hunitSymm]
        simp
      _ = star phase.val • (phase.val • psi.1) := by rw [smul_smul]
      _ = star phase.val • phi.1 := by rw [← hphi]

theorem samePhaseRay_trans {phi psi chi : NonzeroState}
    (hphi : SamePhaseRay phi psi) (hpsi : SamePhaseRay psi chi) :
    SamePhaseRay phi chi := by
  rcases hphi with ⟨u, hu⟩
  rcases hpsi with ⟨v, hv⟩
  refine ⟨⟨u.val * v.val, ?_⟩, ?_⟩
  · calc
      (u.val * v.val) * star (u.val * v.val) =
          (u.val * star u.val) * (v.val * star v.val) := by
            rw [star_mul]
            ring
      _ = 1 := by rw [u.unit, v.unit, one_mul]
  · calc
      phi.1 = u.val • psi.1 := hu
      _ = u.val • (v.val • chi.1) := by rw [hv]
      _ = (u.val * v.val) • chi.1 := by rw [smul_smul]

/-- The setoid whose equivalence classes are nonzero Jones amplitudes modulo
their physically invisible global phase. -/
def samePhaseRaySetoid : Setoid NonzeroState where
  r := SamePhaseRay
  iseqv := ⟨samePhaseRay_refl, samePhaseRay_symm, samePhaseRay_trans⟩

/-- An intensity-preserving pure Jones state, with global phase forgotten. -/
def PhaseRay := Quotient samePhaseRaySetoid

/-- Form the global-phase equivalence class of a nonzero Jones amplitude. -/
def phaseRayOf (psi : NonzeroState) : PhaseRay := Quotient.mk _ psi

/-- A unit phase preserves the pure coherency matrix. -/
theorem unitPhase_toCoherency (phase : UnitPhase) (psi : JonesVec) :
    (phase.val • psi).toCoherency = psi.toCoherency := by
  change JonesVec.toCoherency (fun i => phase.val * psi i) = psi.toCoherency
  exact JonesVec.toCoherency_globalPhase phase.val psi phase.unit

/-- A unit phase preserves Jones intensity. -/
theorem unitPhase_intensity (phase : UnitPhase) (psi : JonesVec) :
    (phase.val • psi).intensity = psi.intensity := by
  apply Complex.ofReal_injective
  simpa only [JonesVec.toCoherency_trace] using
    congrArg Matrix.trace (unitPhase_toCoherency phase psi)

/-- Phase-ray equivalence implies equality of pure coherency matrices. -/
theorem samePhaseRay_toCoherency_eq {phi psi : NonzeroState}
    (h : SamePhaseRay phi psi) : phi.1.toCoherency = psi.1.toCoherency := by
  rcases h with ⟨phase, hphi⟩
  rw [hphi]
  exact unitPhase_toCoherency phase psi.1

/-- Equality of pure coherency matrices recovers the unique global phase up
to the fixed unit-modulus convention. -/
theorem samePhaseRay_of_toCoherency_eq {phi psi : NonzeroState}
    (h : phi.1.toCoherency = psi.1.toCoherency) : SamePhaseRay phi psi := by
  obtain ⟨phase, hphase, hphi⟩ :=
    JonesVec.exists_unit_smul_eq_of_toCoherency_eq psi.2 h
  refine ⟨unitPhaseOfNormEqOne phase hphase, ?_⟩
  simpa [unitPhaseOfNormEqOne] using hphi

/-- The unit-phase relation and equality of nonzero pure coherency matrices
are equivalent. -/
theorem samePhaseRay_iff_toCoherency_eq {phi psi : NonzeroState} :
    SamePhaseRay phi psi ↔ phi.1.toCoherency = psi.1.toCoherency :=
  ⟨samePhaseRay_toCoherency_eq, samePhaseRay_of_toCoherency_eq⟩

/-- Quotient equality has the expected unit-phase characterization. -/
theorem phaseRayOf_eq_iff_samePhaseRay (phi psi : NonzeroState) :
    phaseRayOf phi = phaseRayOf psi ↔ SamePhaseRay phi psi := by
  constructor
  · intro h
    change samePhaseRaySetoid.r phi psi
    exact Quotient.exact h
  · intro h
    change Quotient.mk samePhaseRaySetoid phi = Quotient.mk samePhaseRaySetoid psi
    exact Quotient.sound h

/-- Quotient equality is exactly equality of pure coherency matrices. -/
theorem phaseRayOf_eq_iff_toCoherency_eq (phi psi : NonzeroState) :
    phaseRayOf phi = phaseRayOf psi ↔ phi.1.toCoherency = psi.1.toCoherency := by
  rw [phaseRayOf_eq_iff_samePhaseRay, samePhaseRay_iff_toCoherency_eq]

/-- The nonzero rank-one part of the coherency cone. -/
abbrev RankOneCoherency := { C : Coherency // C.IsJonesRankOne }

/-- Send a phase class to its well-defined pure coherency representative. -/
def phaseRayToRankOneCoherency : PhaseRay → RankOneCoherency :=
  Quotient.lift
    (fun psi : NonzeroState => ⟨psi.1.toCoherency, ⟨psi.1, psi.2, rfl⟩⟩)
    (by
      intro phi psi h
      exact Subtype.ext (samePhaseRay_toCoherency_eq h))

@[simp]
theorem phaseRayToRankOneCoherency_phaseRayOf (psi : NonzeroState) :
    phaseRayToRankOneCoherency (phaseRayOf psi) =
      ⟨psi.1.toCoherency, ⟨psi.1, psi.2, rfl⟩⟩ := rfl

/-- Choose the nonzero Jones factor supplied by the Jones-rank-one predicate. -/
noncomputable def nonzeroFactor (C : RankOneCoherency) : NonzeroState :=
  ⟨Classical.choose C.2, (Classical.choose_spec C.2).1⟩

theorem nonzeroFactor_toCoherency (C : RankOneCoherency) :
    (nonzeroFactor C).1.toCoherency = C.1 := by
  simpa [nonzeroFactor] using (Classical.choose_spec C.2).2

/-- Return to a phase class by choosing any Jones factor.  The choice is
independent of the representative by the quotient relation. -/
noncomputable def phaseRayOfRankOne (C : RankOneCoherency) : PhaseRay :=
  phaseRayOf (nonzeroFactor C)

theorem phaseRayToRankOneCoherency_phaseRayOfRankOne (C : RankOneCoherency) :
    phaseRayToRankOneCoherency (phaseRayOfRankOne C) = C := by
  apply Subtype.ext
  change (nonzeroFactor C).1.toCoherency = C.1
  exact nonzeroFactor_toCoherency C

theorem phaseRayOfRankOne_phaseRayToRankOneCoherency (ray : PhaseRay) :
    phaseRayOfRankOne (phaseRayToRankOneCoherency ray) = ray := by
  refine Quotient.inductionOn ray ?_
  intro psi
  apply Quotient.sound
  apply samePhaseRay_of_toCoherency_eq
  calc
    (nonzeroFactor
        (phaseRayToRankOneCoherency (phaseRayOf psi))).1.toCoherency =
        (phaseRayToRankOneCoherency (phaseRayOf psi)).1 :=
      nonzeroFactor_toCoherency _
    _ = psi.1.toCoherency := rfl

/-- The phase quotient and the nonzero Jones-rank-one coherency cone are
equivalent.  This packages factorization, global-phase uniqueness, and
rank-one physicality into one reusable interface. -/
noncomputable def phaseRayEquivRankOneCoherency :
    PhaseRay ≃ RankOneCoherency where
  toFun := phaseRayToRankOneCoherency
  invFun := phaseRayOfRankOne
  left_inv := phaseRayOfRankOne_phaseRayToRankOneCoherency
  right_inv := phaseRayToRankOneCoherency_phaseRayOfRankOne

end JonesVec

end LeanPolar
