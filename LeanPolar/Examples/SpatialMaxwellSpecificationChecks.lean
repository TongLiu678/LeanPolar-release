module

public import LeanPolar.Maxwell.SpatialJones

/-! Regression examples for the source-aware spatial Maxwell specification. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

private def zeroOperators : SpatialMaxwellOperators PUnit where
  curl := fun _ _ => 0
  div := fun _ _ => 0
  curl_add := by simp
  curl_smul := by simp
  div_curl := by simp
  div_add := by simp
  div_smul := by simp

private def zeroSystem : SpatialBianisotropicSystem PUnit where
  omega := 0
  epsilon := fun _ => 0
  mu := fun _ => 0
  xi := fun _ => 0
  zeta := fun _ => 0
  electric := fun _ => 0
  magnetic := fun _ => 0
  displacement := fun _ => 0
  induction := fun _ => 0
  charge := fun _ => 0
  current := fun _ => 0
  operators := zeroOperators
  displacement_eq := by intro x; simp [zeroOperators]
  induction_eq := by intro x; simp [zeroOperators]
  faraday := by intro x; simp [zeroOperators]
  ampere := by intro x; simp [zeroOperators]
  gauss_electric := by intro x; simp [zeroOperators]
  gauss_magnetic := by intro x; simp [zeroOperators]

example : zeroSystem.SourceFree := by
  constructor <;> intro x <;> simp [zeroSystem]

example (x : PUnit) :
    zeroSystem.operators.curl zeroSystem.magnetic x =
      -((-Complex.I * (zeroSystem.omega : ℂ)) • zeroSystem.displacement x) := by
  exact SpatialBianisotropicSystem.sourceFree_ampere
    (system := zeroSystem) (by
      constructor <;> intro y <;> simp [zeroSystem]) x

example (x : PUnit) :
    zeroSystem.operators.div zeroSystem.current x =
      (-Complex.I * (zeroSystem.omega : ℂ)) * zeroSystem.charge x := by
  exact SpatialBianisotropicSystem.continuity_equation zeroSystem x

example (system : SpatialBianisotropicSystem PUnit)
    (homega : system.omega ≠ 0) (x : PUnit) :
    system.operators.div system.induction x = 0 := by
  exact SpatialBianisotropicSystem.derived_gauss_magnetic system homega x

example (system : SpatialBianisotropicSystem PUnit)
    {n : PropagationDirection} (frame : OrientedTransverseFrame n)
    (htrans : ∀ x, MaxwellTransverse n (system.electric x)) (x : PUnit) :
    (frame.ofJones (system.jonesField frame htrans x)).field =
      system.electric x := by
  exact system.ofJones_jonesField_field frame htrans x

example :
    ∀ x : PUnit, zeroSystem.operators.div zeroSystem.current x = 0 := by
  intro x
  exact SpatialBianisotropicSystem.sourceFree_continuity
    (system := zeroSystem) (by
      constructor <;> intro y <;> simp [zeroSystem]) x

end
end Examples
end LeanPolar
