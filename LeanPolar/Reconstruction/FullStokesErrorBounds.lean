module

public import LeanPolar.Reconstruction.IdealFullStokes
import Mathlib.Tactic.Linarith

/-!
# Exact-real noise bounds for ideal full-Stokes reconstruction

Noise is additive and independently bounded in the six `H,V,D,A,R,L`
channels.  These theorems cover the circular coordinate explicitly.
-/

@[expose] public section

namespace LeanPolar

namespace IdealFullStokes

/-- Every six-state analyzer perturbation has absolute value at most `ε`. -/
def ComponentwiseBoundedNoise (ε : ℝ)
    (noise : IdealSixAnalyzer.Measurement) : Prop :=
  ∀ channel, |noise channel| ≤ ε

/-- Add channelwise noise to a six-state measurement. -/
def addNoise (measurement noise : IdealSixAnalyzer.Measurement) :
    IdealSixAnalyzer.Measurement :=
  fun channel => measurement channel + noise channel

private theorem abs_sub_noise_le {ε a b : ℝ}
    (ha : |a| ≤ ε) (hb : |b| ≤ ε) : |a - b| ≤ 2 * ε := by
  rw [sub_eq_add_neg]
  calc
    |a + -b| ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]
    _ ≤ ε + ε := add_le_add ha hb
    _ = 2 * ε := by ring

private theorem abs_add_noise_le {ε a b : ℝ}
    (ha : |a| ≤ ε) (hb : |b| ≤ ε) : |a + b| ≤ 2 * ε := by
  calc
    |a + b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add ha hb
    _ = 2 * ε := by ring

theorem reconstruct_addNoise_s0_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s0 - s.s0| ≤
      2 * ε := by
  have hEq :
      (reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s0 - s.s0 =
        noise 0 + noise 1 := by
    simp [reconstruct, addNoise, IdealSixAnalyzer.measure,
      IdealSixAnalyzer.modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hEq]
  exact abs_add_noise_le (hNoise 0) (hNoise 1)

theorem reconstruct_addNoise_s1_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s1 - s.s1| ≤
      2 * ε := by
  have hEq :
      (reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s1 - s.s1 =
        noise 0 - noise 1 := by
    simp [reconstruct, addNoise, IdealSixAnalyzer.measure,
      IdealSixAnalyzer.modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hEq]
  exact abs_sub_noise_le (hNoise 0) (hNoise 1)

theorem reconstruct_addNoise_s2_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s2 - s.s2| ≤
      2 * ε := by
  have hEq :
      (reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s2 - s.s2 =
        noise 2 - noise 3 := by
    simp [reconstruct, addNoise, IdealSixAnalyzer.measure,
      IdealSixAnalyzer.modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hEq]
  exact abs_sub_noise_le (hNoise 2) (hNoise 3)

theorem reconstruct_addNoise_s3_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s3 - s.s3| ≤
      2 * ε := by
  have hEq :
      (reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)).s3 - s.s3 =
        noise 4 - noise 5 := by
    simp [reconstruct, addNoise, IdealSixAnalyzer.measure,
      IdealSixAnalyzer.modulation, FullStokesPolarimeter.measure,
      Stokes.fullCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  rw [hEq]
  exact abs_sub_noise_le (hNoise 4) (hNoise 5)

/-- Complete four-coordinate `L¹` reconstruction error. -/
def l1ReconstructionError (estimate truth : Stokes) : ℝ :=
  |estimate.s0 - truth.s0| + |estimate.s1 - truth.s1| +
    |estimate.s2 - truth.s2| + |estimate.s3 - truth.s3|

/-- Componentwise `ε`-bounded six-channel noise induces at most `8ε` full
Stokes `L¹` error. -/
theorem reconstruct_addNoise_l1_error {ε : ℝ} (s : Stokes)
    (noise : IdealSixAnalyzer.Measurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    l1ReconstructionError
      (reconstruct (addNoise (IdealSixAnalyzer.measure s) noise)) s ≤ 8 * ε := by
  have h0 := reconstruct_addNoise_s0_error s noise hNoise
  have h1 := reconstruct_addNoise_s1_error s noise hNoise
  have h2 := reconstruct_addNoise_s2_error s noise hNoise
  have h3 := reconstruct_addNoise_s3_error s noise hNoise
  unfold l1ReconstructionError
  linarith

end IdealFullStokes

end LeanPolar
