module

public import LeanPolar.Maxwell.UniaxialIdealSixMeasurement

/-!
# Consumer check for the restricted uniaxial ideal-measurement bridge

This is a generic exact-real composition check, not a physical calibration or
an arbitrary-medium Maxwell claim.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

example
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
      JonesVec.toStokes psi :=
  opticAxisXWaveOfJones_idealSixAnalyzerMeasure_reconstruct
    epsilonParallel epsilonPerp mu hmu omega waveNumber homega psi hdisp

end
end MaxwellBridge
end LeanPolar
