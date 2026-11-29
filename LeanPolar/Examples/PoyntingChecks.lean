module

public import LeanPolar.Maxwell.Poynting

/-! Regression checks for the bounded isotropic Poynting/Jones bridge. -/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : 0 < omega)
    (helectric : MaxwellTransverse direction electric) :
    poyntingFluxAlong direction electric
        (magneticFromElectric medium omega waveNumber direction electric) =
      (waveNumber / (2 * omega * medium.mu)) * phasorIntensity electric := by
  exact poyntingFluxAlong_magneticFromElectric medium omega waveNumber direction
    electric homega helectric

example (medium : IsotropicMedium) (omega waveNumber : ℝ)
    (direction : PropagationDirection) (electric : ComplexSpatialVector)
    (homega : 0 < omega) (hwave : 0 < waveNumber)
    (helectric : MaxwellTransverse direction electric) :
    0 ≤ poyntingFluxAlong direction electric
        (magneticFromElectric medium omega waveNumber direction electric) := by
  exact poyntingFluxAlong_magneticFromElectric_nonneg medium omega waveNumber
    direction electric homega hwave helectric

end
end Examples
end LeanPolar
