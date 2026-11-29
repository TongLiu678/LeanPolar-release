module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave
public import LeanPolar.Jones.PureStateDiagram
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Ring

/-!
# Fixed-direction Maxwell/Jones bridge

This module connects LeanPolar Jones phasors to Physlib's monochromatic vacuum
wave travelling in the positive x direction.  The two Jones components are the
y/z electric-field amplitudes in that fixed transverse basis.

The carrier convention is exp(i tau), and LeanPolar keeps its fixed algebraic
Stokes convention S3 = -2 im(C01).  No laboratory handedness convention is
asserted here.
-/

@[expose] public section

namespace LeanPolar

namespace JonesVec

/-- Build a Jones phasor from signed real amplitudes and real phases. -/
noncomputable def ofAmplitudePhase (E₀ φ : Fin 2 → ℝ) : JonesVec :=
  fun i => (E₀ i : ℂ) * Complex.exp ((φ i : ℂ) * Complex.I)

/-- Canonical nonnegative component amplitudes of a Jones vector. -/
noncomputable def canonicalAmplitude (ψ : JonesVec) : Fin 2 → ℝ :=
  fun i => ‖ψ i‖

/-- Canonical component phases, with Mathlib's zero-safe argument convention. -/
noncomputable def canonicalPhase (ψ : JonesVec) : Fin 2 → ℝ :=
  fun i => Complex.arg (ψ i)

/-- Canonical norm/argument parameters reconstruct every Jones vector, including zero. -/
@[simp]
theorem ofAmplitudePhase_canonicalAmplitude_canonicalPhase (ψ : JonesVec) :
    ofAmplitudePhase ψ.canonicalAmplitude ψ.canonicalPhase = ψ := by
  funext i
  simp [ofAmplitudePhase, canonicalAmplitude, canonicalPhase]

/-- Cartesian expansion of one amplitude/phase component. -/
theorem ofAmplitudePhase_apply_eq_cos_add_sin_mul_I
    (E₀ φ : Fin 2 → ℝ) (i : Fin 2) :
    ofAmplitudePhase E₀ φ i =
      (E₀ i : ℂ) *
        ((Real.cos (φ i) : ℂ) + (Real.sin (φ i) : ℂ) * Complex.I) := by
  simp only [ofAmplitudePhase]
  rw [Complex.exp_ofReal_mul_I]

@[simp]
theorem ofAmplitudePhase_apply_re (E₀ φ : Fin 2 → ℝ) (i : Fin 2) :
    (ofAmplitudePhase E₀ φ i).re = E₀ i * Real.cos (φ i) := by
  rw [ofAmplitudePhase_apply_eq_cos_add_sin_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]

@[simp]
theorem ofAmplitudePhase_apply_im (E₀ φ : Fin 2 → ℝ) (i : Fin 2) :
    (ofAmplitudePhase E₀ φ i).im = E₀ i * Real.sin (φ i) := by
  rw [ofAmplitudePhase_apply_eq_cos_add_sin_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]

/-- LeanPolar's S3 coordinate expressed directly through Jones components. -/
theorem toStokes_s3_eq_re_im (ψ : JonesVec) :
    (toStokes ψ).s3 =
      2 * (ψ 0).re * (ψ 1).im - 2 * (ψ 0).im * (ψ 1).re := by
  simp [toStokes, Coherency.toStokes, toCoherency,
    Matrix.vecMulVec_apply, Complex.mul_im]
  ring

/-- General relative-phase formula for LeanPolar's fixed algebraic S3 convention. -/
theorem ofAmplitudePhase_toStokes_s3 (E₀ φ : Fin 2 → ℝ) :
    (toStokes (ofAmplitudePhase E₀ φ)).s3 =
      2 * E₀ 0 * E₀ 1 * Real.sin (φ 1 - φ 0) := by
  rw [toStokes_s3_eq_re_im]
  simp only [ofAmplitudePhase_apply_re, ofAmplitudePhase_apply_im,
    Real.sin_sub]
  ring

end JonesVec

namespace MaxwellBridge

/-- Space-time phase of a positive-x travelling harmonic wave. -/
noncomputable def wavePhase (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (t : Time) (x : Space 3) : ℝ :=
  k * (𝓕.c : ℝ) * t.val - k * x 0

/-- The common unit complex carrier carrying all space-time dependence. -/
noncomputable def carrier (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (t : Time) (x : Space 3) : ℂ :=
  Complex.exp ((wavePhase 𝓕 k t x : ℂ) * Complex.I)

/-- The carrier is the explicit cos-plus-i-sin convention. -/
theorem carrier_eq_cos_add_sin_mul_I (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (t : Time) (x : Space 3) :
    carrier 𝓕 k t x =
      (Real.cos (wavePhase 𝓕 k t x) : ℂ) +
        (Real.sin (wavePhase 𝓕 k t x) : ℂ) * Complex.I := by
  simpa [carrier] using
    (Complex.exp_ofReal_mul_I (wavePhase 𝓕 k t x))

/-- The common carrier has unit complex norm. -/
@[simp]
theorem carrier_norm (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (t : Time) (x : Space 3) :
    ‖carrier 𝓕 k t x‖ = 1 := by
  simp [carrier]

/-- The Maxwell carrier is an algebraic unit phase. -/
theorem carrier_mul_star_eq_one (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (t : Time) (x : Space 3) :
    carrier 𝓕 k t x * star (carrier 𝓕 k t x) = 1 := by
  simpa [Complex.star_def, carrier_norm] using
    (Complex.mul_conj' (carrier 𝓕 k t x))

/-- The common Maxwell carrier leaves the Jones coherency matrix unchanged. -/
theorem carrier_smul_toCoherency (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (ψ : JonesVec) (t : Time) (x : Space 3) :
    JonesVec.toCoherency (carrier 𝓕 k t x • ψ) =
      JonesVec.toCoherency ψ :=
  JonesVec.toCoherency_smul_of_norm_eq_one _ _ (carrier_norm 𝓕 k t x)

/-- The common Maxwell carrier leaves Jones-induced Stokes coordinates unchanged. -/
theorem carrier_smul_toStokes (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (ψ : JonesVec) (t : Time) (x : Space 3) :
    JonesVec.toStokes (carrier 𝓕 k t x • ψ) = JonesVec.toStokes ψ :=
  JonesVec.toStokes_smul_of_norm_eq_one _ _ (carrier_norm 𝓕 k t x)

/-- The positive x direction used by the fixed-direction adapter. -/
noncomputable def positiveXDirection : Space.Direction 3 :=
  ⟨Space.basis (d := 3) 0, by simp⟩

/-- The Physlib wave has no longitudinal electric component. -/
theorem harmonicWaveX_longitudinal_eq_zero
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) :
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      t x 0 = 0 :=
  Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_zero
    𝓕 k E₀ φ t x

/-- Each transverse Physlib electric component is the real part of the same
carrier multiplying its Jones phasor component. -/
theorem harmonicWaveX_transverse_eq_re_carrier_mul_jones
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) (t : Time) (x : Space 3) (i : Fin 2) :
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      t x i.succ =
      Complex.re (carrier 𝓕 k t x * JonesVec.ofAmplitudePhase E₀ φ i) := by
  rw [Electromagnetism.ElectromagneticPotential.harmonicWaveX_electricField_succ
    𝓕 k hk E₀ φ t x i]
  rw [carrier_eq_cos_add_sin_mul_I]
  rw [JonesVec.ofAmplitudePhase_apply_eq_cos_add_sin_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, mul_one, zero_add, add_zero, sub_zero]
  simp only [wavePhase, Real.cos_add]
  ring

/-- Construct the fixed-direction Physlib wave from an arbitrary Jones vector
using its canonical norm/argument parameters. -/
noncomputable def harmonicWaveXOfJones
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (ψ : JonesVec) :
    Electromagnetism.ElectromagneticPotential 3 :=
  Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k
    ψ.canonicalAmplitude ψ.canonicalPhase

/-- The canonical arbitrary-Jones wave is represented directly by the original
Jones vector rather than by its reconstructed norm/argument expression. -/
theorem harmonicWaveXOfJones_transverse_eq_re_carrier_mul
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (ψ : JonesVec) (t : Time) (x : Space 3) (i : Fin 2) :
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (harmonicWaveXOfJones 𝓕 k ψ) t x i.succ =
      Complex.re (carrier 𝓕 k t x * ψ i) := by
  simpa only [harmonicWaveXOfJones,
    JonesVec.ofAmplitudePhase_canonicalAmplitude_canonicalPhase] using
    (harmonicWaveX_transverse_eq_re_carrier_mul_jones 𝓕 k hk
      ψ.canonicalAmplitude ψ.canonicalPhase t x i)

/-- A single certificate tying Physlib's Maxwell and plane-wave facts, both
electric-field component formulas, and LeanPolar's Jones/Stokes facts to the
same fixed-direction harmonic wave and phasor. -/
structure HarmonicWaveXJonesCertificate
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ)
    (E₀ φ : Fin 2 → ℝ) : Prop where
  isExtrema :
    Electromagnetism.ElectromagneticPotential.IsExtrema 𝓕
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ) 0
  isPlaneWave :
    Electromagnetism.ElectromagneticPotential.IsPlaneWave 𝓕
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      positiveXDirection
  longitudinal : ∀ (t : Time) (x : Space 3),
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      t x 0 = 0
  transverse : ∀ (t : Time) (x : Space 3) (i : Fin 2),
    Electromagnetism.ElectromagneticPotential.electricField 𝓕.c
      (Electromagnetism.ElectromagneticPotential.harmonicWaveX 𝓕 k E₀ φ)
      t x i.succ =
      Complex.re (carrier 𝓕 k t x * JonesVec.ofAmplitudePhase E₀ φ i)
  stokesCarrierInvariant : ∀ (t : Time) (x : Space 3),
    JonesVec.toStokes
        (fun i => carrier 𝓕 k t x * JonesVec.ofAmplitudePhase E₀ φ i) =
      JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)
  stokesPhysical :
    (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).Physical
  stokesFullyPolarized : JonesVec.ofAmplitudePhase E₀ φ ≠ 0 →
    (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).FullyPolarized
  stokesS0_eq_intensity :
    (JonesVec.toStokes (JonesVec.ofAmplitudePhase E₀ φ)).s0 =
      (JonesVec.ofAmplitudePhase E₀ φ).intensity

/-- The bundled phase-one certificate for Physlib's positive-x harmonic family. -/
theorem harmonicWaveXJonesCertificate
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (E₀ φ : Fin 2 → ℝ) :
    HarmonicWaveXJonesCertificate 𝓕 k E₀ φ := by
  refine {
    isExtrema :=
      Electromagnetism.ElectromagneticPotential.harmonicWaveX_isExtrema
        𝓕 k hk E₀ φ
    isPlaneWave := ?_
    longitudinal := harmonicWaveX_longitudinal_eq_zero 𝓕 k E₀ φ
    transverse :=
      harmonicWaveX_transverse_eq_re_carrier_mul_jones 𝓕 k hk E₀ φ
    stokesCarrierInvariant := fun t x =>
      JonesVec.toStokes_globalPhase _ _ (carrier_mul_star_eq_one 𝓕 k t x)
    stokesPhysical := JonesVec.toStokes_physical _
    stokesFullyPolarized := fun hψ => JonesVec.toStokes_fullyPolarized hψ
    stokesS0_eq_intensity := JonesVec.toStokes_s0_eq_intensity _ }
  simpa only [positiveXDirection] using
    (Electromagnetism.ElectromagneticPotential.harmonicWaveX_isPlaneWave
      𝓕 k hk E₀ φ)

/-- Every Jones vector therefore has a canonical fixed-direction harmonic-wave
certificate; the nonzero condition is required only to use its fully-polarized field. -/
theorem harmonicWaveXOfJonesCertificate
    (𝓕 : Electromagnetism.FreeSpace) (k : ℝ) (hk : k ≠ 0)
    (ψ : JonesVec) :
    HarmonicWaveXJonesCertificate 𝓕 k
      ψ.canonicalAmplitude ψ.canonicalPhase :=
  harmonicWaveXJonesCertificate 𝓕 k hk
    ψ.canonicalAmplitude ψ.canonicalPhase

end MaxwellBridge

end LeanPolar
