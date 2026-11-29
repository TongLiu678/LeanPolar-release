module

public import LeanPolar

/-!
# Root-import regression for the uniaxial optic-axis slice

This file is deliberately outside `LeanPolar.lean`: it verifies that a
consumer importing the public root can use the new optic-axis Jones recovery
theorem.  It is a development import gate, not a full `lake build` receipt.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

example (epsilonParallel epsilonPerp mu : ℂ) (hmu : mu ≠ 0)
    (omega waveNumber : ℝ) (homega : omega ≠ 0) (psi : JonesVec)
    (hdisp : OpticAxisXDispersion epsilonPerp mu omega waveNumber) :
    (opticAxisXWaveOfJones epsilonParallel epsilonPerp mu hmu omega waveNumber
      homega psi hdisp).toJones positiveXFrame
        (opticAxisXWaveOfJones_transverse epsilonParallel epsilonPerp mu hmu
          omega waveNumber homega psi hdisp) = psi :=
  opticAxisXWaveOfJones_toJones epsilonParallel epsilonPerp mu hmu
    omega waveNumber homega psi hdisp

end
end MaxwellBridge
end LeanPolar
