module

public import LeanPolar.Maxwell.TravelingPhasor

/-! Non-vacuity and convention regressions for the actual derivative backend.
These are kernel proofs, not native-decide fixtures or sampled PDE checks. -/

@[expose] public section

namespace LeanPolar.Examples.TravelingPhasorChecks
open MaxwellBridge

theorem nonzero_linear_wave : travelingElectric (0 : PhyslibSpace) 1 = 1 :=
  travelingElectric_nonzero

theorem old_faraday_fails :
    complexCurl travelingElectric (0 : PhyslibSpace) 2 ≠ travelingMagnetic 0 2 :=
  traveling_old_faraday_rejected

theorem old_ampere_fails :
    complexCurl travelingMagnetic (0 : PhyslibSpace) 1 ≠ -travelingElectric 0 1 :=
  traveling_old_ampere_rejected

theorem linear_wave_four_equations :
    complexCurl travelingElectric = (-Complex.I) • travelingMagnetic ∧
    complexCurl travelingMagnetic = Complex.I • travelingElectric ∧
    complexDiv travelingElectric = 0 ∧ complexDiv travelingMagnetic = 0 :=
  ⟨travelingElectric_curl, travelingMagnetic_curl,
    travelingElectric_div, travelingMagnetic_div⟩

theorem circular_wave_four_equations :
    complexCurl travelingCircularElectric = (-Complex.I) • travelingCircularMagnetic ∧
    complexCurl travelingCircularMagnetic = Complex.I • travelingCircularElectric ∧
    complexDiv travelingCircularElectric = 0 ∧ complexDiv travelingCircularMagnetic = 0 :=
  ⟨travelingCircularElectric_curl, travelingCircularMagnetic_curl,
    travelingCircularElectric_div, travelingCircularMagnetic_div⟩

theorem circular_rotation_sign (t : ℝ) (x : PhyslibSpace) :
    travelingTimeReconstruction travelingCircularElectric t x 1 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 2) t -
    travelingTimeReconstruction travelingCircularElectric t x 2 *
      deriv (fun u => travelingTimeReconstruction travelingCircularElectric u x 1) t = -1 :=
  travelingCircular_oriented_rotation t x

theorem actual_physlib_reconstruction
    (𝓕 : Electromagnetism.FreeSpace) (t : Time) (x : PhyslibSpace) (i : Fin 3) :
    travelingTimeReconstruction travelingElectric ((𝓕.c : ℝ) * t.val) x i =
      Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
        (Electromagnetism.ElectromagneticPotential.harmonicWaveX
          𝓕 1 ![1, 0] ![0, 0]) t x i :=
  travelingElectric_physlib_reconstruction 𝓕 t x i

end LeanPolar.Examples.TravelingPhasorChecks
