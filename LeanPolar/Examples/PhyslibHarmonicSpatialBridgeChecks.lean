module

public import LeanPolar.Maxwell.PhyslibHarmonicSpatialBridge

/-!
# Compile-time checks for the concrete Physlib harmonic spatial bridge
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib
open Time
open _root_.Electromagnetism

noncomputable section

example (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ)
    (t : Time) (x : Space 3) :
    MaxwellTransverse positiveXPropagation
      (harmonicElectricComplexField 𝓕 k E₀ φ t x) := by
  exact harmonicElectricComplexField_positiveX_transverse 𝓕 k E₀ φ t x

example (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ)
    (t : Time) (hk : k ≠ 0) :
    complexDiv (complexCurl (harmonicElectricComplexField 𝓕 k E₀ φ t)) = 0 := by
  exact harmonicElectricComplexField_div_curl_eq_zero 𝓕 k E₀ φ t hk

end
end MaxwellBridge
end LeanPolar
