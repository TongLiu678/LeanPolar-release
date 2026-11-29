module

public import LeanPolar.Maxwell.PhyslibComplexCalculus
public import LeanPolar.Maxwell.HarmonicWaveXMaxwellWitness

/-!
# A concrete spatial field extracted from Physlib's harmonic Maxwell witness

The existing Physlib bridge proves the real-time Maxwell laws for the
positive-x harmonic potential.  This file feeds one fixed-time electric field
slice into the new complex spatial-calculus backend (with zero imaginary
part), proves the required spatial regularity, and verifies ordinary
positive-x transversality.  The result is a concrete source of Jones fields
for the spatial API; it remains a time-domain slice and does not claim a
frequency-domain phasor refinement.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

open Physlib
open Time
open _root_.Electromagnetism
open _root_.Electromagnetism.ElectromagneticPotential

noncomputable section

def harmonicElectricComplexField
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time) :
    ComplexSpatialField :=
  fun x i =>
    (ElectromagneticPotential.electricField 𝓕.c
      (ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ) t x i : ℂ)

@[simp]
theorem realPartField_harmonicElectricComplexField
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time) :
    realPartField (harmonicElectricComplexField 𝓕 k E₀ φ t) =
      (ElectromagneticPotential.electricField 𝓕.c
        (ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ) t) := by
  funext x
  ext i
  simp [realPartField, harmonicElectricComplexField]

@[simp]
theorem imagPartField_harmonicElectricComplexField
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time) :
    imagPartField (harmonicElectricComplexField 𝓕 k E₀ φ t) = 0 := by
  funext x
  ext i
  simp [imagPartField, harmonicElectricComplexField]

theorem harmonicElectricComplexField_regular
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time)
    (hk : k ≠ 0) :
    ComplexSpatialRegularity (harmonicElectricComplexField 𝓕 k E₀ φ t) := by
  constructor
  · rw [realPartField_harmonicElectricComplexField]
    refine contDiff_euclidean.mpr ?_
    intro i
    exact ElectromagneticPotential.electricField_apply_contDiff_space
      (i := i) (n := 2)
      (A := ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      (c := 𝓕.c)
      (by simpa using
        (ElectromagneticPotential.harmonicWaveX_contDiff
          (n := (2 + 1 : WithTop ℕ∞)) 𝓕 k E₀ φ)) t
  · rw [imagPartField_harmonicElectricComplexField]
    exact contDiff_const

theorem harmonicElectricComplexField_div_curl_eq_zero
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time)
    (hk : k ≠ 0) :
    complexDiv (complexCurl (harmonicElectricComplexField 𝓕 k E₀ φ t)) = 0 := by
  exact complexCurl_divergence_free _
    (harmonicElectricComplexField_regular 𝓕 k E₀ φ t hk)

theorem harmonicElectricComplexField_positiveX_transverse
    (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    MaxwellTransverse positiveXPropagation
      (harmonicElectricComplexField 𝓕 k E₀ φ t x) := by
  simp [MaxwellTransverse, harmonicElectricComplexField,
    positiveXPropagation, positiveXAxis, complexBilinearDot, complexify,
    Fin.sum_univ_three,
    ElectromagneticPotential.harmonicWaveX_electricField_zero]

end
end MaxwellBridge
end LeanPolar
