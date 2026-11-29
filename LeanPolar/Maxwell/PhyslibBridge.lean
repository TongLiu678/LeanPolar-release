module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations

/-!
# Physlib three-dimensional Maxwell bridge

Physlib already contains sourceful, time-domain Maxwell equations in the
three-dimensional vector-calculus presentation.  This file packages the
assumptions needed by those theorems and re-exports the four laws under the
LeanPolar Maxwell namespace.

This is a bridge/specification layer.  It does not identify the real-time
Physlib fields with a complex frequency-domain phasor, and it does not prove
existence, uniqueness, interface scattering, or numerical refinement.  Those
are separate mathematical translations rather than consequences of merely
importing the Maxwell laws.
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

/-- A smooth Physlib electromagnetic potential and current satisfying the
Euler--Lagrange extremum condition used by Physlib's Maxwell theorem. -/
structure PhyslibMaxwellWitness where
  freeSpace : _root_.Electromagnetism.FreeSpace
  potential : _root_.Electromagnetism.ElectromagneticPotential 3
  current : _root_.Electromagnetism.LorentzCurrentDensity 3
  extrema :
    _root_.Electromagnetism.ElectromagneticPotential.IsExtrema
      freeSpace potential current
  potential_smooth : ContDiff ℝ ∞ potential
  current_smooth : ContDiff ℝ ∞ current

namespace PhyslibMaxwellWitness

theorem gauss_electric (witness : PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⬝ witness.potential.electricField witness.freeSpace.c t) x =
      witness.current.chargeDensity witness.freeSpace.c t x /
        witness.freeSpace.ε₀ := by
  rw [((isExtrema_iff_gauss_ampere_magneticFieldMatrix
    witness.potential_smooth witness.current witness.current_smooth
    (𝓕 := witness.freeSpace)).mp witness.extrema t x).1]

theorem gauss_magnetic (witness : PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⬝ witness.potential.magneticField witness.freeSpace.c t) x = 0 := by
  have hA : ContDiff ℝ 2 witness.potential.val :=
    witness.potential_smooth.of_le ENat.LEInfty.out
  have hvector : ContDiff ℝ 2
      (witness.potential.vectorPotential witness.freeSpace.c t) :=
    vectorPotential_contDiff_space witness.potential hA t
  rw [magneticField_eq_3D,
    div_of_curl_eq_zero _ hvector]
  simp only [Pi.zero_apply]

theorem ampere (witness : PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⨯ witness.potential.magneticField witness.freeSpace.c t) x =
      witness.freeSpace.μ₀ • witness.current.currentDensity witness.freeSpace.c t x +
        witness.freeSpace.μ₀ • witness.freeSpace.ε₀ •
          ∂ₜ (fun τ => witness.potential.electricField witness.freeSpace.c τ x) t := by
  ext i
  have hdE := ((isExtrema_iff_gauss_ampere_magneticFieldMatrix
    witness.potential_smooth witness.current witness.current_smooth
    (𝓕 := witness.freeSpace)).mp witness.extrema t x).2 i
  rw [← magneticField_curl_eq_magneticFieldMatrix] at hdE
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← mul_assoc,
    hdE, add_sub_cancel]
  exact witness.potential_smooth.of_le ENat.LEInfty.out

theorem faraday (witness : PhyslibMaxwellWitness)
    (t : Time) (x : Space) :
    (∇ ⨯ witness.potential.electricField witness.freeSpace.c t) x =
      -∂ₜ (fun τ => witness.potential.magneticField witness.freeSpace.c τ x) t := by
  have hV := witness.potential_smooth
  rw [electricField_eq_3D, magneticField_eq_3D]
  change curl ((-(fun τ y => ∇ (witness.potential.scalarPotential
      witness.freeSpace.c τ) y) t -
      (fun τ y => ∂ₜ (fun σ => witness.potential.vectorPotential
        witness.freeSpace.c σ y) τ) t)) x = _
  rw [curl_sub, curl_neg, curl_of_grad_eq_zero, time_deriv_curl_commute]
  simp only [neg_zero, Pi.sub_apply, Pi.zero_apply, zero_sub]
  all_goals fun_prop

end PhyslibMaxwellWitness

end
end MaxwellBridge
end LeanPolar
