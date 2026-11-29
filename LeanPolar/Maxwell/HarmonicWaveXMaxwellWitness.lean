module

public import LeanPolar.Maxwell.HarmonicWaveX
public import LeanPolar.Maxwell.PhyslibBridge

/-!
# A concrete Physlib Maxwell witness for the harmonic Jones family

`HarmonicWaveX.lean` already gives the Jones/Stokes interpretation of
Physlib's positive-x harmonic wave.  This module closes the remaining
semantic gap at the sourceful Maxwell interface: the same potential is
bundled as a `PhyslibMaxwellWitness` with zero four-current, and the four
time-domain Maxwell laws are then obtained from the bridge theorems.

The result is intentionally concrete.  It does not claim a general
frequency-domain-to-time-domain refinement for arbitrary media; it proves the
declared vacuum harmonic family is an actual witness for the existing Physlib
Maxwell semantics.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open ContDiff
open Time
open Space
open _root_.Electromagnetism
open _root_.Electromagnetism.ElectromagneticPotential
open _root_.Electromagnetism.ThreeDimension

noncomputable section

/-- The positive-x Physlib harmonic wave, viewed as a concrete zero-current
Maxwell witness. -/
def harmonicWaveXMaxwellWitness
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0) :
    PhyslibMaxwellWitness :=
  {
    freeSpace := 𝓕
    potential := ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ
    current := 0
    extrema := by
      simpa using
        (ElectromagneticPotential.harmonicWaveX_isExtrema
          𝓕 k hk E₀ φ)
    potential_smooth := by
      exact ElectromagneticPotential.harmonicWaveX_contDiff
        ∞ 𝓕 k E₀ φ
    current_smooth := by
      change ContDiff ℝ ∞ (fun _ : SpaceTime 3 => (0 : Lorentz.Vector 3))
      exact contDiff_const
  }

/-- The concrete harmonic Jones family satisfies Gauss' electric law in the
Physlib time-domain semantics. -/
theorem harmonicWaveXMaxwellWitness_gauss_electric
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    (∇ ⬝ (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.electricField
      𝓕.c t) x =
      (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).current.chargeDensity
        𝓕.c t x / 𝓕.ε₀ := by
  exact PhyslibMaxwellWitness.gauss_electric
    (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk) t x

/-- The concrete harmonic Jones family satisfies Gauss' magnetic law. -/
theorem harmonicWaveXMaxwellWitness_gauss_magnetic
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    (∇ ⬝ (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.magneticField
      𝓕.c t) x = 0 := by
  exact PhyslibMaxwellWitness.gauss_magnetic
    (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk) t x

/-- The concrete harmonic Jones family satisfies Ampère's law. -/
theorem harmonicWaveXMaxwellWitness_ampere
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    (∇ ⨯ (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.magneticField
      𝓕.c t) x =
      𝓕.μ₀ • (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).current.currentDensity
        𝓕.c t x +
        𝓕.μ₀ • 𝓕.ε₀ •
          ∂ₜ (fun τ =>
            (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.electricField
              𝓕.c τ x) t := by
  exact PhyslibMaxwellWitness.ampere
    (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk) t x

/-- The concrete harmonic Jones family satisfies Faraday's law. -/
theorem harmonicWaveXMaxwellWitness_faraday
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (hk : k ≠ 0)
    (t : Time) (x : Space 3) :
    (∇ ⨯ (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.electricField
      𝓕.c t) x =
      -∂ₜ (fun τ =>
        (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk).potential.magneticField
          𝓕.c τ x) t := by
  exact PhyslibMaxwellWitness.faraday
    (harmonicWaveXMaxwellWitness 𝓕 k E₀ φ hk) t x

end
end MaxwellBridge
end LeanPolar
