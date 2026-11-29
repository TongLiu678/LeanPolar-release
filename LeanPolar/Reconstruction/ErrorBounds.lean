module

public import LeanPolar.Reconstruction.IdealLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact-real perturbation bounds for ideal linear-Stokes reconstruction

Noise is additive in the four analyzer channels and is bounded independently in
each channel.  Every bound below keeps the analyzer factor `1/2` and the inverse
scaling explicit; no normalization is hidden in the definitions.
-/

@[expose] public section

namespace LeanPolar

namespace IdealLinear

/-- Every analyzer-channel perturbation has absolute value at most `ε`. -/
def ComponentwiseBoundedNoise (ε : ℝ) (noise : LinearMeasurement) : Prop :=
  ∀ channel, |noise channel| ≤ ε

/-- Add a channelwise perturbation to an ideal measurement. -/
def addNoise (measurement noise : LinearMeasurement) : LinearMeasurement :=
  fun channel => measurement channel + noise channel

/-- Under componentwise `ε`-bounded channel noise, the reconstructed `S₀` error
is at most `2ε`. -/
theorem reconstruct_addNoise_s0_error {ε : ℝ} (_hε : 0 ≤ ε) (s : Stokes)
    (noise : LinearMeasurement) (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s0 - s.s0| ≤
      2 * ε := by
  calc
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s0 - s.s0| =
        |noise 0 + noise 2| := by
          congr 1
          simp [reconstruct, addNoise, IdealFourAnalyzer.measure,
            IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
            Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          ring
    _ ≤ |noise 0| + |noise 2| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add (hNoise 0) (hNoise 2)
    _ = 2 * ε := by ring

/-- Under componentwise `ε`-bounded channel noise, the reconstructed `S₁` error
is at most `2ε`. -/
theorem reconstruct_addNoise_s1_error {ε : ℝ} (_hε : 0 ≤ ε) (s : Stokes)
    (noise : LinearMeasurement) (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s1 - s.s1| ≤
      2 * ε := by
  calc
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s1 - s.s1| =
        |noise 0 - noise 2| := by
          congr 1
          simp [reconstruct, addNoise, IdealFourAnalyzer.measure,
            IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
            Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          ring
    _ = |noise 0 + -noise 2| := by rw [sub_eq_add_neg]
    _ ≤ |noise 0| + |-noise 2| := abs_add_le _ _
    _ = |noise 0| + |noise 2| := by rw [abs_neg]
    _ ≤ ε + ε := add_le_add (hNoise 0) (hNoise 2)
    _ = 2 * ε := by ring

/-- Under componentwise `ε`-bounded channel noise, the reconstructed `S₂` error
is at most `2ε`. -/
theorem reconstruct_addNoise_s2_error {ε : ℝ} (_hε : 0 ≤ ε) (s : Stokes)
    (noise : LinearMeasurement) (hNoise : ComponentwiseBoundedNoise ε noise) :
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s2 - s.s2| ≤
      2 * ε := by
  calc
    |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s2 - s.s2| =
        |noise 1 - noise 3| := by
          congr 1
          simp [reconstruct, addNoise, IdealFourAnalyzer.measure,
            IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
            Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
          ring
    _ = |noise 1 + -noise 3| := by rw [sub_eq_add_neg]
    _ ≤ |noise 1| + |-noise 3| := abs_add_le _ _
    _ = |noise 1| + |noise 3| := by rw [abs_neg]
    _ ≤ ε + ε := add_le_add (hNoise 1) (hNoise 3)
    _ = 2 * ε := by ring

/-- The ideal linear inverse always fixes the unobserved circular coordinate to
zero, independently of the input measurement and perturbation. -/
theorem reconstruct_addNoise_s3_eq_zero (measurement noise : LinearMeasurement) :
    (reconstruct (addNoise measurement noise)).s3 = 0 := by
  rfl

/-- Complete four-coordinate `L¹` error between two Stokes vectors. -/
def l1ReconstructionError (estimate truth : Stokes) : ℝ :=
  |estimate.s0 - truth.s0| + |estimate.s1 - truth.s1| +
    |estimate.s2 - truth.s2| + |estimate.s3 - truth.s3|

/-- On the linear-Stokes subspace, componentwise `ε`-bounded channel noise
induces at most `6ε` complete Stokes `L¹` reconstruction error. -/
theorem reconstruct_addNoise_l1_error {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes)
    (hLinear : s.Linear) (noise : LinearMeasurement)
    (hNoise : ComponentwiseBoundedNoise ε noise) :
    l1ReconstructionError
        (reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)) s ≤ 6 * ε := by
  have h0 := reconstruct_addNoise_s0_error hε s noise hNoise
  have h1 := reconstruct_addNoise_s1_error hε s noise hNoise
  have h2 := reconstruct_addNoise_s2_error hε s noise hNoise
  have h3 :
      |(reconstruct (addNoise (IdealFourAnalyzer.measure s) noise)).s3 - s.s3| = 0 := by
    rw [reconstruct_addNoise_s3_eq_zero]
    simp [Stokes.Linear] at hLinear
    rw [hLinear]
    simp
  unfold l1ReconstructionError
  rw [h3]
  linarith

/-- Measurement-space residual obtained by re-measuring the reconstructed
Stokes vector and subtracting the supplied four-channel measurement. -/
noncomputable def residual (measurement : LinearMeasurement) : LinearMeasurement :=
  fun channel =>
    IdealFourAnalyzer.measure (reconstruct measurement) channel - measurement channel

/-- The closed-form inverse interpolates the supplied `0°` channel exactly. -/
theorem residual_zero_deg (measurement : LinearMeasurement) : residual measurement 0 = 0 := by
  simp [residual, reconstruct, IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
    LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- The closed-form inverse interpolates the supplied `90°` channel exactly. -/
theorem residual_ninety_deg (measurement : LinearMeasurement) : residual measurement 2 = 0 := by
  simp [residual, reconstruct, IdealFourAnalyzer.measure, IdealFourAnalyzer.modulation,
    LinearPolarimeter.measure, Stokes.linearCoordinates, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]
  ring

/-- Every exactly consistent ideal measurement has zero re-measurement
residual. -/
theorem residual_measure (s : Stokes) : residual (IdealFourAnalyzer.measure s) = 0 := by
  ext channel
  fin_cases channel <;>
    simp [residual, reconstruct, IdealFourAnalyzer.measure,
      IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
      Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring

/-- The `0°` residual remains exactly zero for an additively perturbed input. -/
theorem residual_addNoise_zero_deg (s : Stokes) (noise : LinearMeasurement) :
    residual (addNoise (IdealFourAnalyzer.measure s) noise) 0 = 0 :=
  residual_zero_deg _

/-- The `90°` residual remains exactly zero for an additively perturbed input. -/
theorem residual_addNoise_ninety_deg (s : Stokes) (noise : LinearMeasurement) :
    residual (addNoise (IdealFourAnalyzer.measure s) noise) 2 = 0 :=
  residual_ninety_deg _

/-- For componentwise `ε`-bounded channel noise, every re-measurement residual
channel has absolute value at most `2ε`.  The bound includes the exact-zero
`0°` and `90°` channels. -/
theorem residual_addNoise_abs_le {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes)
    (noise : LinearMeasurement) (hNoise : ComponentwiseBoundedNoise ε noise)
    (channel : Fin 4) :
    |residual (addNoise (IdealFourAnalyzer.measure s) noise) channel| ≤ 2 * ε := by
  have h0 := (abs_le.mp (hNoise 0))
  have h1 := (abs_le.mp (hNoise 1))
  have h2 := (abs_le.mp (hNoise 2))
  have h3 := (abs_le.mp (hNoise 3))
  fin_cases channel
  · simp [residual, reconstruct, addNoise, IdealFourAnalyzer.measure,
      IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
      Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring_nf
    simp
    linarith
  · simp [residual, reconstruct, addNoise, IdealFourAnalyzer.measure,
      IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
      Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [abs_le]
    constructor <;> linarith
  · simp [residual, reconstruct, addNoise, IdealFourAnalyzer.measure,
      IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
      Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring_nf
    simp
    linarith
  · simp [residual, reconstruct, addNoise, IdealFourAnalyzer.measure,
      IdealFourAnalyzer.modulation, LinearPolarimeter.measure,
      Stokes.linearCoordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rw [abs_le]
    constructor <;> linarith

end IdealLinear

end LeanPolar
