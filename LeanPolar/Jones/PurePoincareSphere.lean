module

public import LeanPolar.Jones.PhaseRay
public import LeanPolar.Stokes.PoincareBall

/-!
# Unit Jones phase rays and the Poincare sphere

`PhaseRay` quotients a nonzero Jones vector only by global `U(1)` phase, so
it deliberately retains intensity. This module imposes unit Jones intensity
before taking that quotient. The resulting quotient is equivalent to the
algebraic unit Poincare sphere.

The result is about LeanPolar's fixed Jones/coherency/Stokes convention. It
does not choose a laboratory handedness for `S3`, introduce a topology on the
sphere, or make a Maxwell, instrument, or numerical claim.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace Stokes

/-- The algebraic unit Poincare sphere, represented by named real coordinates.
No topological or differential structure is claimed by this abbreviation. -/
abbrev PoincareSphere := {p : PoincareCoordinates // p.OnSphere}

end Stokes

namespace JonesVec

/-- Jones amplitudes normalized to the repository's total intensity `1`. -/
abbrev UnitIntensityState := {psi : JonesVec // psi.intensity = 1}

/-- Unit intensity excludes the zero Jones amplitude. -/
theorem unitIntensity_ne_zero (psi : UnitIntensityState) : psi.1 ≠ 0 := by
  intro hzero
  have hI : psi.1.intensity = 0 := (intensity_eq_zero_iff psi.1).2 hzero
  rw [psi.2] at hI
  norm_num at hI

/-- Forget the proof of unit intensity while retaining the nonzero state needed
by the previously defined global-phase quotient. -/
def unitIntensityToNonzeroState (psi : UnitIntensityState) : NonzeroState :=
  ⟨psi.1, unitIntensity_ne_zero psi⟩

/-- Same global-phase relation restricted to unit-intensity Jones amplitudes. -/
def SameUnitPhaseRay (phi psi : UnitIntensityState) : Prop :=
  SamePhaseRay (unitIntensityToNonzeroState phi) (unitIntensityToNonzeroState psi)

theorem sameUnitPhaseRay_refl (psi : UnitIntensityState) : SameUnitPhaseRay psi psi :=
  samePhaseRay_refl _

theorem sameUnitPhaseRay_symm {phi psi : UnitIntensityState}
    (h : SameUnitPhaseRay phi psi) : SameUnitPhaseRay psi phi :=
  samePhaseRay_symm h

theorem sameUnitPhaseRay_trans {phi psi chi : UnitIntensityState}
    (hphi : SameUnitPhaseRay phi psi) (hpsi : SameUnitPhaseRay psi chi) :
    SameUnitPhaseRay phi chi :=
  samePhaseRay_trans hphi hpsi

/-- The phase equivalence relation on unit-intensity Jones amplitudes. -/
def sameUnitPhaseRaySetoid : Setoid UnitIntensityState where
  r := SameUnitPhaseRay
  iseqv := ⟨sameUnitPhaseRay_refl, sameUnitPhaseRay_symm, sameUnitPhaseRay_trans⟩

/-- Unit-intensity Jones amplitudes modulo global unit phase. Unlike
`PhaseRay`, this quotient has no remaining intensity degree of freedom. -/
def UnitPhaseRay := Quotient sameUnitPhaseRaySetoid

/-- Form the normalized phase-ray class of a unit-intensity amplitude. -/
def unitPhaseRayOf (psi : UnitIntensityState) : UnitPhaseRay := Quotient.mk _ psi

theorem unitPhaseRayOf_eq_iff_sameUnitPhaseRay (phi psi : UnitIntensityState) :
    unitPhaseRayOf phi = unitPhaseRayOf psi ↔ SameUnitPhaseRay phi psi := by
  constructor
  · intro h
    change sameUnitPhaseRaySetoid.r phi psi
    exact Quotient.exact h
  · intro h
    change Quotient.mk sameUnitPhaseRaySetoid phi = Quotient.mk sameUnitPhaseRaySetoid psi
    exact Quotient.sound h

/-- A unit-intensity Jones amplitude produces a normalized physical Stokes
state. -/
noncomputable def unitStateToNormalizedStokes (psi : UnitIntensityState) :
    Stokes.NormalizedPhysicalStokes :=
  ⟨psi.1.toStokes, ⟨psi.1.toStokes_physical, by
    rw [toStokes_s0]
    exact psi.2⟩⟩

/-- A unit Jones amplitude is fully polarized, hence maps to the unit
Poincare sphere rather than merely the closed Poincare ball. -/
noncomputable def unitStateToPoincareSphere (psi : UnitIntensityState) : Stokes.PoincareSphere :=
  ⟨(Stokes.NormalizedPhysicalStokes.toPoincareClosedBall
      (unitStateToNormalizedStokes psi)).1,
    (Stokes.NormalizedPhysicalStokes.fullyPolarized_iff_onSphere
      (unitStateToNormalizedStokes psi)).1 (by
        simpa [unitStateToNormalizedStokes] using
          (toStokes_fullyPolarized (unitIntensity_ne_zero psi)))⟩

/-- Unit global phase is invisible to the normalized Poincare coordinates. -/
theorem sameUnitPhaseRay_unitStateToPoincareSphere_eq
    {phi psi : UnitIntensityState} (h : SameUnitPhaseRay phi psi) :
    unitStateToPoincareSphere phi = unitStateToPoincareSphere psi := by
  rcases h with ⟨phase, hphi⟩
  change phi.1 = phase.val • psi.1 at hphi
  have hstokes : phi.1.toStokes = psi.1.toStokes := by
    calc
      phi.1.toStokes = (phase.val • psi.1).toStokes := by rw [hphi]
      _ = psi.1.toStokes := toStokes_globalPhase phase.val psi.1 phase.unit
  have hnorm : unitStateToNormalizedStokes phi = unitStateToNormalizedStokes psi := by
    apply Subtype.ext
    exact hstokes
  apply Subtype.ext
  change
    (Stokes.NormalizedPhysicalStokes.toPoincareClosedBall
      (unitStateToNormalizedStokes phi)).1 =
      (Stokes.NormalizedPhysicalStokes.toPoincareClosedBall
        (unitStateToNormalizedStokes psi)).1
  exact congrArg Subtype.val
    (congrArg Stokes.NormalizedPhysicalStokes.toPoincareClosedBall hnorm)

/-- The Poincare point represented by a normalized phase ray. -/
noncomputable def unitPhaseRayToPoincareSphere : UnitPhaseRay → Stokes.PoincareSphere :=
  Quotient.lift unitStateToPoincareSphere (by
    intro phi psi h
    exact sameUnitPhaseRay_unitStateToPoincareSphere_eq h)

@[simp]
theorem unitPhaseRayToPoincareSphere_unitPhaseRayOf (psi : UnitIntensityState) :
    unitPhaseRayToPoincareSphere (unitPhaseRayOf psi) =
      unitStateToPoincareSphere psi := rfl

/-- Insert unit intensity into an algebraic Poincare-sphere point. -/
def poincareSphereToNormalizedStokes (p : Stokes.PoincareSphere) :
    Stokes.NormalizedPhysicalStokes :=
  Stokes.NormalizedPhysicalStokes.ofPoincareClosedBall ⟨p.1, le_of_eq p.2⟩

/-- The normalized Stokes state constructed from a sphere point is fully
polarized. -/
theorem poincareSphereToNormalizedStokes_fullyPolarized
    (p : Stokes.PoincareSphere) :
    (poincareSphereToNormalizedStokes p).1.FullyPolarized := by
  apply (Stokes.NormalizedPhysicalStokes.fullyPolarized_iff_onSphere
    (poincareSphereToNormalizedStokes p)).2
  simpa [poincareSphereToNormalizedStokes] using p.2

/-- Every algebraic Poincare-sphere point has a unit-intensity Jones factor. -/
theorem exists_unitState_toPoincareSphere_eq (p : Stokes.PoincareSphere) :
    ∃ psi : UnitIntensityState, unitStateToPoincareSphere psi = p := by
  let s : Stokes.NormalizedPhysicalStokes := poincareSphereToNormalizedStokes p
  have hPSD : s.1.toCoherency.PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s.1).2 s.2.1
  have hdet : Matrix.det s.1.toCoherency = 0 :=
    (Stokes.fullyPolarized_iff_toCoherency_det_zero s.intensity_pos).1
      (by simpa [s] using poincareSphereToNormalizedStokes_fullyPolarized p)
  have hC0 : s.1.toCoherency ≠ 0 := by
    intro hzero
    have htrace := congrArg Matrix.trace hzero
    rw [Stokes.toCoherency_trace, s.2.2] at htrace
    norm_num at htrace
  obtain ⟨psi, hpsi, hcoh⟩ :=
    exists_ne_zero_and_toCoherency_eq_of_posSemidef_det_eq_zero s.1.toCoherency
      hPSD hdet hC0
  have hstokes : psi.toStokes = s.1 := by
    change Coherency.toStokes psi.toCoherency = s.1
    rw [hcoh]
    exact Coherency.toStokes_toCoherency s.1
  have hunit : psi.intensity = 1 := by
    calc
      psi.intensity = psi.toStokes.s0 := (toStokes_s0 psi).symm
      _ = s.1.s0 := congrArg Stokes.s0 hstokes
      _ = 1 := s.2.2
  refine ⟨⟨psi, hunit⟩, ?_⟩
  apply Subtype.ext
  have hnorm : unitStateToNormalizedStokes ⟨psi, hunit⟩ = s := by
    apply Subtype.ext
    exact hstokes
  change
    (Stokes.NormalizedPhysicalStokes.toPoincareClosedBall
      (unitStateToNormalizedStokes ⟨psi, hunit⟩)).1 = p.1
  rw [hnorm]
  simp [s, poincareSphereToNormalizedStokes,
    Stokes.NormalizedPhysicalStokes.toPoincareClosedBall_ofPoincareClosedBall]

/-- A chosen unit Jones factor for a Poincare-sphere point. Choice affects
only its global phase, which the following quotient removes. -/
noncomputable def poincareSphereFactor (p : Stokes.PoincareSphere) : UnitIntensityState :=
  Classical.choose (exists_unitState_toPoincareSphere_eq p)

theorem poincareSphereFactor_toPoincareSphere (p : Stokes.PoincareSphere) :
    unitStateToPoincareSphere (poincareSphereFactor p) = p :=
  Classical.choose_spec (exists_unitState_toPoincareSphere_eq p)

/-- Send a Poincare-sphere point back to its phase-ray class. -/
noncomputable def poincareSphereToUnitPhaseRay (p : Stokes.PoincareSphere) :
    UnitPhaseRay :=
  unitPhaseRayOf (poincareSphereFactor p)

@[simp]
theorem unitPhaseRayToPoincareSphere_poincareSphereToUnitPhaseRay
    (p : Stokes.PoincareSphere) :
    unitPhaseRayToPoincareSphere (poincareSphereToUnitPhaseRay p) = p := by
  exact poincareSphereFactor_toPoincareSphere p

/-- Equality of normalized Poincare coordinates recovers the global-phase
equivalence of their unit Jones representatives. -/
theorem sameUnitPhaseRay_of_unitStateToPoincareSphere_eq
    {phi psi : UnitIntensityState}
    (h : unitStateToPoincareSphere phi = unitStateToPoincareSphere psi) :
    SameUnitPhaseRay phi psi := by
  apply samePhaseRay_of_toCoherency_eq
  have hp : (unitStateToPoincareSphere phi).1 =
      (unitStateToPoincareSphere psi).1 := congrArg Subtype.val h
  have hstokes : phi.1.toStokes = psi.1.toStokes := by
    ext <;>
      simp only [unitStateToPoincareSphere, unitStateToNormalizedStokes,
        Stokes.NormalizedPhysicalStokes.toPoincareClosedBall] at hp ⊢
    · rw [toStokes_s0, toStokes_s0]
      exact phi.2.trans psi.2.symm
    · exact congrArg Stokes.PoincareCoordinates.p1 hp
    · exact congrArg Stokes.PoincareCoordinates.p2 hp
    · exact congrArg Stokes.PoincareCoordinates.p3 hp
  change phi.1.toCoherency = psi.1.toCoherency
  rw [← Coherency.toCoherency_toStokes phi.1.toCoherency phi.1.toCoherency_isHermitian,
    ← Coherency.toCoherency_toStokes psi.1.toCoherency psi.1.toCoherency_isHermitian]
  exact congrArg Stokes.toCoherency hstokes

/-- The quotient map from unit Jones phase rays to the Poincare sphere is
injective. -/
theorem unitPhaseRayToPoincareSphere_injective :
    Function.Injective unitPhaseRayToPoincareSphere := by
  intro x y h
  revert h
  refine Quotient.inductionOn₂ x y ?_
  intro phi psi hphi
  apply (unitPhaseRayOf_eq_iff_sameUnitPhaseRay phi psi).2
  change unitStateToPoincareSphere phi = unitStateToPoincareSphere psi at hphi
  exact sameUnitPhaseRay_of_unitStateToPoincareSphere_eq hphi

/-- The quotient map from unit Jones phase rays to the Poincare sphere is
surjective. -/
theorem unitPhaseRayToPoincareSphere_surjective :
    Function.Surjective unitPhaseRayToPoincareSphere := by
  intro p
  exact ⟨poincareSphereToUnitPhaseRay p,
    unitPhaseRayToPoincareSphere_poincareSphereToUnitPhaseRay p⟩

/-- Unit-intensity Jones vectors modulo global `U(1)` phase are equivalent to
the algebraic unit Poincare sphere. -/
noncomputable def unitPhaseRayEquivPoincareSphere :
    UnitPhaseRay ≃ Stokes.PoincareSphere :=
  Equiv.ofBijective unitPhaseRayToPoincareSphere
    ⟨unitPhaseRayToPoincareSphere_injective,
      unitPhaseRayToPoincareSphere_surjective⟩

end JonesVec

end LeanPolar
