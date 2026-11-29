module

public import LeanPolar.Jones.IdealSixMeasurement
public import LeanPolar.Maxwell.UniaxialOpticAxis

/-!
# Ideal six-state measurement of the uniaxial optic-axis Jones wave

This module composes two already explicit restricted constructions:

1. a homogeneous frequency-domain uniaxial plane wave with signed x-axis
   wave vector under the explicit optic-axis dispersion hypothesis, and
2. exact H/V/D/A/R/L ideal analyzer measurement and reconstruction.

It proves that Jones coordinates extracted in positiveXFrame from that
specific Maxwell construction are recovered exactly after ideal full-Stokes
measurement. It does not assert a result for arbitrary propagation directions,
arbitrary media, finite optical elements, calibrated instruments, or hardware.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-- The restricted uniaxial optic-axis Maxwell/Jones construction commutes
with direct ideal six-state analyzer measurement and reconstruction. -/
theorem opticAxisXWaveOfJones_idealSixAnalyzerMeasure_reconstruct
    (epsilonParallel epsilonPerp mu : Complex) (hmu : Not (mu = 0))
    (omega waveNumber : Real) (homega : Not (omega = 0))
    (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    IdealFullStokes.reconstruct
        (JonesVec.idealSixAnalyzerMeasure
          ((opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega
            waveNumber homega psi hdisp).toJones positiveXFrame
              (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu
                hmu omega waveNumber homega psi hdisp))) =
      JonesVec.toStokes psi := by
  rw [opticAxisXWaveOfJones_toJones]
  exact JonesVec.idealSixAnalyzerMeasure_reconstruct psi

end
end MaxwellBridge
end LeanPolar
