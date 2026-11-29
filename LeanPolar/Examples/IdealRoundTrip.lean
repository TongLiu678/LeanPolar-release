module

public import LeanPolar.Reconstruction.ErrorBounds

@[expose] public section

namespace LeanPolar

/-- The closed-form inverse recovers the three observed Stokes coordinates and
sets the unobserved circular coordinate to zero. -/
example (s : Stokes) :
    IdealLinear.reconstruct (IdealFourAnalyzer.measure s) =
      { s0 := s.s0, s1 := s.s1, s2 := s.s2, s3 := 0 } :=
  IdealLinear.reconstruct_measure s

/-- A componentwise `ε`-bounded perturbation changes reconstructed `S₀` by at
most `2ε`; the nonnegativity assumption on `ε` is explicit. -/
example {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes) (noise : LinearMeasurement)
    (hNoise : IdealLinear.ComponentwiseBoundedNoise ε noise) :
    |(IdealLinear.reconstruct
        (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise)).s0 - s.s0| ≤ 2 * ε :=
  IdealLinear.reconstruct_addNoise_s0_error hε s noise hNoise

example {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes) (noise : LinearMeasurement)
    (hNoise : IdealLinear.ComponentwiseBoundedNoise ε noise) :
    |(IdealLinear.reconstruct
        (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise)).s1 - s.s1| ≤ 2 * ε :=
  IdealLinear.reconstruct_addNoise_s1_error hε s noise hNoise

example {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes) (noise : LinearMeasurement)
    (hNoise : IdealLinear.ComponentwiseBoundedNoise ε noise) :
    |(IdealLinear.reconstruct
        (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise)).s2 - s.s2| ≤ 2 * ε :=
  IdealLinear.reconstruct_addNoise_s2_error hε s noise hNoise

example (measurement noise : LinearMeasurement) :
    (IdealLinear.reconstruct (IdealLinear.addNoise measurement noise)).s3 = 0 :=
  IdealLinear.reconstruct_addNoise_s3_eq_zero measurement noise

/-- On the linear-Stokes subspace, the complete four-coordinate `L¹` error is
at most `6ε`. -/
example {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes) (hLinear : s.Linear)
    (noise : LinearMeasurement)
    (hNoise : IdealLinear.ComponentwiseBoundedNoise ε noise) :
    IdealLinear.l1ReconstructionError
        (IdealLinear.reconstruct
          (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise)) s ≤ 6 * ε :=
  IdealLinear.reconstruct_addNoise_l1_error hε s hLinear noise hNoise

/-- Re-measuring the reconstruction of an ideal consistent measurement has
exactly zero residual. -/
example (s : Stokes) :
    IdealLinear.residual (IdealFourAnalyzer.measure s) = 0 :=
  IdealLinear.residual_measure s

/-- The `0°` and `90°` channels are interpolated exactly even after additive
noise, while every residual channel is uniformly bounded by `2ε`. -/
example (s : Stokes) (noise : LinearMeasurement) :
    IdealLinear.residual
      (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise) 0 = 0 :=
  IdealLinear.residual_addNoise_zero_deg s noise

example (s : Stokes) (noise : LinearMeasurement) :
    IdealLinear.residual
      (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise) 2 = 0 :=
  IdealLinear.residual_addNoise_ninety_deg s noise

example {ε : ℝ} (hε : 0 ≤ ε) (s : Stokes) (noise : LinearMeasurement)
    (hNoise : IdealLinear.ComponentwiseBoundedNoise ε noise) (channel : Fin 4) :
    |IdealLinear.residual
      (IdealLinear.addNoise (IdealFourAnalyzer.measure s) noise) channel| ≤ 2 * ε :=
  IdealLinear.residual_addNoise_abs_le hε s noise hNoise channel

/-- Zero intensity and a fully polarized Stokes-cone boundary state both lie in
the exact round-trip domain. -/
example : IdealLinear.reconstruct (IdealFourAnalyzer.measure Stokes.dark) = Stokes.dark :=
  IdealLinear.reconstruct_measure_linear Stokes.dark (by rfl)

example :
    IdealLinear.reconstruct (IdealFourAnalyzer.measure Stokes.horizontal) =
      Stokes.horizontal :=
  IdealLinear.reconstruct_measure_linear Stokes.horizontal (by rfl)

end LeanPolar
