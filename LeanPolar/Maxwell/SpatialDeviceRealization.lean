module

public import LeanPolar.Maxwell.SpatialJones
public import LeanPolar.Maxwell.SpatialPolarizationField
public import LeanPolar.Mueller.ReciprocalPhysicality
public import LeanPolar.Mueller.DeterministicTrace

/-!
# Pointwise spatial device realization

`SpatialSpecification` describes Maxwell fields and coefficient fields, while
the Mueller layers describe finite optical channels.  This module supplies
the missing typed interface between them: a spatially varying Jones device
whose local members are passive and reciprocal in a declared transverse
frame.  The resulting Mueller and Stokes fields inherit physicality and
pointwise intensity monotonicity.

This is deliberately a pointwise realization theorem.  It does not assert
that an arbitrary coefficient field solves a Maxwell boundary-value problem;
the latter still needs regularity, interface, and existence hypotheses.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

open MuellerEnsemble
open scoped ComplexOrder

/-! ## Local device data -/

/-- A spatially varying Jones device in a fixed polarization frame. -/
structure SpatialJonesDevice (Point : Type) where
  jones : Point → JonesMat
  passive : ∀ x, JonesMat.IsPassive (jones x)
  reciprocal : ∀ x, IsReciprocalJones (jones x)

/-- The local Mueller field induced by a spatial Jones device. -/
noncomputable def SpatialJonesDevice.muellerField
    {Point : Type} (device : SpatialJonesDevice Point) :
    Point → MuellerMatrix :=
  fun x => LeanPolar.inducedMueller (device.jones x)

/-- Pointwise action of a spatial Mueller field on a Stokes field. -/
def SpatialJonesDevice.actStokesField
    {Point : Type} (device : SpatialJonesDevice Point)
    (stokes : Point → Stokes) : Point → Stokes :=
  fun x => (device.muellerField x).act (stokes x)

theorem SpatialJonesDevice.muellerField_covarianceAdmissible
    {Point : Type} (device : SpatialJonesDevice Point) (x : Point) :
    (device.muellerField x).CovarianceAdmissible := by
  exact LeanPolar.inducedMueller_covarianceAdmissible (device.jones x)

theorem SpatialJonesDevice.muellerField_reciprocal
    {Point : Type} (device : SpatialJonesDevice Point) (x : Point) :
    IsReciprocalJones (device.jones x) :=
  device.reciprocal x

theorem SpatialJonesDevice.actStokesField_physical
    {Point : Type} (device : SpatialJonesDevice Point)
    (stokes : Point → Stokes)
    (hphysical : ∀ x, (stokes x).Physical) (x : Point) :
    (device.actStokesField stokes x).Physical := by
  unfold SpatialJonesDevice.actStokesField SpatialJonesDevice.muellerField
  rw [inducedMueller_act]
  exact JonesMat.actStokes_physical (device.jones x) (stokes x)
    (hphysical x)

/-! ## Deterministic trace bridge -/

/-- A passive Jones element induces a Mueller action that does not increase
the total-intensity coordinate of any physical Stokes state. -/
theorem inducedMueller_act_s0_le_of_passive
    {J : JonesMat} (hJ : JonesMat.IsPassive J)
    (s : Stokes) (hs : s.Physical) :
    ((LeanPolar.inducedMueller J).act s).s0 ≤ s.s0 := by
  rw [LeanPolar.inducedMueller_act]
  have hC : s.toCoherency.PosSemidef :=
    (Stokes.toCoherency_posSemidef_iff s).2 hs
  have htrace := MuellerEnsemble.passive_actCoherency_trace_le hJ
    s.toCoherency hC
  have hHerm :
      (JonesMat.actCoherency J s.toCoherency).IsHermitian :=
    JonesMat.actCoherency_isHermitian J s.toCoherency
      (Stokes.toCoherency_isHermitian s)
  have hcoh :
      (JonesMat.actStokes J s).toCoherency =
        JonesMat.actCoherency J s.toCoherency := by
    exact Coherency.toCoherency_toStokes
      (JonesMat.actCoherency J s.toCoherency) hHerm
  rw [← hcoh] at htrace
  simpa [coherencyIntensity, Stokes.toCoherency_trace] using htrace

theorem SpatialJonesDevice.actStokesField_s0_le
    {Point : Type} (device : SpatialJonesDevice Point)
    (stokes : Point → Stokes)
    (hphysical : ∀ x, (stokes x).Physical) (x : Point) :
    (device.actStokesField stokes x).s0 ≤ (stokes x).s0 := by
  exact inducedMueller_act_s0_le_of_passive (device.passive x)
    (stokes x) (hphysical x)

/-! ## Maxwell-to-device composition -/

theorem SpatialJonesDevice.actStokesField_on_spatialSystem_physical
    {Point : Type} (device : SpatialJonesDevice Point)
    (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (device.actStokesField
      (system.stokesField frame htrans) x).Physical := by
  exact device.actStokesField_physical
    (system.stokesField frame htrans)
    (fun y => system.stokesField_physical frame htrans y) x

theorem SpatialJonesDevice.actStokesField_on_spatialSystem_s0_le
    {Point : Type} (device : SpatialJonesDevice Point)
    (system : SpatialBianisotropicSystem Point)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : Point) :
    (device.actStokesField
      (system.stokesField frame htrans) x).s0 ≤
      phasorIntensity (system.electric x) := by
  calc
    (device.actStokesField (system.stokesField frame htrans) x).s0 ≤
        (system.stokesField frame htrans x).s0 :=
      device.actStokesField_s0_le
        (system.stokesField frame htrans)
        (fun y => system.stokesField_physical frame htrans y) x
    _ = phasorIntensity (system.electric x) :=
      system.stokesField_s0_eq_phasorIntensity frame htrans x

/-! ## A concrete spatially varying example -/

/-- A pointwise family of ideal linear projectors.  The angle may vary with
the spatial point; no differentiability is needed for this pointwise device
theorem. -/
noncomputable def spatialLinearProjectorDevice
    {Point : Type} (theta : Point → ℝ) : SpatialJonesDevice Point where
  jones := fun x => JonesMat.linearProjector (theta x)
  passive := fun x => JonesMat.linearProjector_isPassive (theta x)
  reciprocal := fun x =>
    MuellerEnsemble.linearProjector_isReciprocalJones (theta x)

theorem spatialLinearProjectorDevice_muellerField_covariance
    {Point : Type} (theta : Point → ℝ) (x : Point) :
    (spatialLinearProjectorDevice theta).muellerField x |>.CovarianceAdmissible :=
  (spatialLinearProjectorDevice theta).muellerField_covarianceAdmissible x

end
end MaxwellBridge
end LeanPolar
