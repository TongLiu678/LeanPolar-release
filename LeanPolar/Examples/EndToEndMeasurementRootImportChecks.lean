module

import LeanPolar

/-!
# External root consumer for the end-to-end ideal measurement bridge

This file intentionally imports only the public root module. It verifies that
the new direct Jones and restricted uniaxial measurement theorems are available
to an ordinary downstream user.
-/

namespace LeanPolar

example (psi : JonesVec) :
    IdealFullStokes.reconstruct (JonesVec.idealSixAnalyzerMeasure psi) =
      JonesVec.toStokes psi :=
  JonesVec.idealSixAnalyzerMeasure_reconstruct psi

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
