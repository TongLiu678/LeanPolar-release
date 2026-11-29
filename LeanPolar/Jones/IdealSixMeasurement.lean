module

public import LeanPolar.Jones.StandardDevices
public import LeanPolar.Jones.State

/-!
# Ideal six-state measurement of pure Jones states

This module closes the exact algebraic path

`Jones vector -> pure coherency -> Stokes -> six ideal analyzer intensities
-> reconstructed Stokes`.

Each channel is defined by applying its ideal Jones projector directly to a
Jones vector and reading the resulting total Stokes intensity. The theorem
below proves that this direct pure-state measurement agrees with the existing
Stokes-side analyzer semantics, and therefore reconstructs the original
Jones-induced Stokes vector exactly.

The result is an ideal exact-real algebraic theorem. It does not model a
calibrated instrument, a detector, noise, finite precision, laboratory
handedness, or arbitrary Maxwell media.
-/

@[expose] public section

namespace LeanPolar

namespace JonesVec

/-- Direct H/V/D/A/R/L ideal analyzer measurement of a pure Jones state.
Each channel applies the corresponding ideal Jones projector and reports its
post-analyzer total Stokes intensity. -/
noncomputable def idealSixAnalyzerMeasure (psi : JonesVec) :
    IdealSixAnalyzer.Measurement :=
  ![
    (toStokes (Matrix.mulVec JonesMat.horizontalProjector psi)).s0,
    (toStokes (Matrix.mulVec JonesMat.verticalProjector psi)).s0,
    (toStokes (Matrix.mulVec JonesMat.diagonalProjector psi)).s0,
    (toStokes (Matrix.mulVec JonesMat.antiDiagonalProjector psi)).s0,
    (toStokes (Matrix.mulVec JonesMat.rightCircularProjector psi)).s0,
    (toStokes (Matrix.mulVec JonesMat.leftCircularProjector psi)).s0
  ]

/-- Direct ideal analyzer measurement of a pure Jones state agrees channelwise
with the existing Jones-projector measurement applied to its coherency/Stokes
coordinates. -/
theorem idealSixAnalyzerMeasure_eq_jonesMeasure (psi : JonesVec) :
    idealSixAnalyzerMeasure psi =
      JonesMat.sixAnalyzerJonesMeasure (toStokes psi) := by
  funext channel
  fin_cases channel <;>
    simp [idealSixAnalyzerMeasure, JonesMat.sixAnalyzerJonesMeasure,
      JonesMat.analyzerIntensity, toStokes_mulVec]

/-- The direct pure-Jones H/V/D/A/R/L measurement reconstructs precisely the
Stokes state extracted from the Jones coherency matrix. This is the
end-to-end commuting measurement theorem. -/
theorem idealSixAnalyzerMeasure_reconstruct (psi : JonesVec) :
    IdealFullStokes.reconstruct (idealSixAnalyzerMeasure psi) = toStokes psi := by
  rw [idealSixAnalyzerMeasure_eq_jonesMeasure]
  exact JonesMat.sixAnalyzerJonesMeasure_reconstruct (toStokes psi)

/-- The same reconstruction theorem stated explicitly through the pure
coherency matrix, making the Jones -> coherency -> Stokes path visible. -/
theorem idealSixAnalyzerMeasure_reconstruct_coherency (psi : JonesVec) :
    IdealFullStokes.reconstruct (idealSixAnalyzerMeasure psi) =
      psi.toCoherency.toStokes := by
  exact idealSixAnalyzerMeasure_reconstruct psi

/-- If a deterministic Jones device acts before ideal measurement, the
reconstructed result is exactly its induced Mueller action on the input
pure-state Stokes vector. -/
theorem idealSixAnalyzerMeasure_after_device (J : JonesMat) (psi : JonesVec) :
    IdealFullStokes.reconstruct
        (idealSixAnalyzerMeasure (Matrix.mulVec J psi)) =
      (inducedMueller J).act (toStokes psi) := by
  rw [idealSixAnalyzerMeasure_reconstruct]
  rw [inducedMueller_act]
  exact toStokes_mulVec J psi

/-- Unit global phase is invisible to the full ideal pure-Jones measurement
and reconstruction chain. -/
theorem idealSixAnalyzerMeasure_reconstruct_globalPhase
    (phase : Complex) (psi : JonesVec) (hphase : norm phase = 1) :
    IdealFullStokes.reconstruct (idealSixAnalyzerMeasure (phase • psi)) =
      IdealFullStokes.reconstruct (idealSixAnalyzerMeasure psi) := by
  rw [idealSixAnalyzerMeasure_reconstruct, idealSixAnalyzerMeasure_reconstruct,
    toStokes_smul_of_norm_eq_one phase psi hphase]

end JonesVec

end LeanPolar
