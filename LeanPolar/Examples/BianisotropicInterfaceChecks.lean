module

public import LeanPolar.Maxwell.BianisotropicInterface

/-!
# Compile-time checks for piecewise bianisotropic interface traces
-/

@[expose] public section

namespace LeanPolar
namespace Examples

open MaxwellBridge

noncomputable section

example {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcharge : ∀ x, data.surfaceCharge x = 0)
    (hcurrent : ∀ x, data.surfaceCurrent x = 0)
    (hmagneticCharge : ∀ x, data.surfaceMagneticCharge x = 0)
    (hmagneticCurrent : ∀ x, data.surfaceMagneticCurrent x = 0) (x : Surface) :
    crossProduct (data.normal x)
        (data.plus.electric x - data.minus.electric x) = 0 := by
  exact data.electric_tangential_continuous_of_no_magnetic_surface_current
    hmagneticCurrent x

example {Surface : Type} (data : MaxwellInterfaceData Surface)
    (hcharge : ∀ x, data.surfaceCharge x = 0)
    (hcurrent : ∀ x, data.surfaceCurrent x = 0)
    (hmagneticCharge : ∀ x, data.surfaceMagneticCharge x = 0)
    (hmagneticCurrent : ∀ x, data.surfaceMagneticCurrent x = 0) :
    ∀ x,
      crossProduct (data.normal x)
          (data.plus.electric x - data.minus.electric x) = 0 ∧
      crossProduct (data.normal x)
          (data.plus.magnetic x - data.minus.magnetic x) = 0 ∧
      complexBilinearDot (data.normal x)
          (data.plus.displacement x - data.minus.displacement x) = 0 ∧
      complexBilinearDot (data.normal x)
          (data.plus.induction x - data.minus.induction x) = 0 := by
  exact data.no_surface_sources hcharge hcurrent hmagneticCharge hmagneticCurrent

example {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (x : Surface) :
    packSpatialPair ((piece.toInterfaceData).minus.displacement x)
        ((piece.toInterfaceData).minus.induction x) =
      ((piece.toInterfaceData).minus.block x).mulVec
        (packSpatialPair ((piece.toInterfaceData).minus.electric x)
          ((piece.toInterfaceData).minus.magnetic x)) := by
  exact piece.toInterfaceData_minus_action x

example {Point Surface : Type}
    (piece : PiecewiseSpatialBianisotropicInterface Point Surface)
    (x : Surface) :
    packSpatialPair ((piece.toInterfaceData).plus.displacement x)
        ((piece.toInterfaceData).plus.induction x) =
      ((piece.toInterfaceData).plus.block x).mulVec
        (packSpatialPair ((piece.toInterfaceData).plus.electric x)
          ((piece.toInterfaceData).plus.magnetic x)) := by
  exact piece.toInterfaceData_plus_action x


example {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (hfreq : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (hnormal : forall x, normal x ≠ 0)
    (helectric :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) = 0)
    (hmagnetic :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) = 0)
    (hdisplacement :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) = 0)
    (hinduction :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) = 0) :
    PiecewiseSpatialBianisotropicInterface Point Surface := by
  exact PiecewiseSpatialBianisotropicInterface.ofNoSurfaceSources
    minus plus minusEmbedding plusEmbedding hfreq normal hnormal helectric
    hmagnetic hdisplacement hinduction

example {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (hfreq : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (hnormal : forall x, normal x ≠ 0)
    (helectric :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) = 0)
    (hmagnetic :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) = 0)
    (hdisplacement :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) = 0)
    (hinduction :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) = 0) :
    forall x,
      crossProduct (normal x)
          (plus.electric (plusEmbedding x) -
            minus.electric (minusEmbedding x)) = 0 ∧
      crossProduct (normal x)
          (plus.magnetic (plusEmbedding x) -
            minus.magnetic (minusEmbedding x)) = 0 ∧
      complexBilinearDot (normal x)
          (plus.displacement (plusEmbedding x) -
            minus.displacement (minusEmbedding x)) = 0 ∧
      complexBilinearDot (normal x)
          (plus.induction (plusEmbedding x) -
            minus.induction (minusEmbedding x)) = 0 := by
  exact PiecewiseSpatialBianisotropicInterface.ofNoSurfaceSources_no_surface_sources
    minus plus minusEmbedding plusEmbedding hfreq normal hnormal helectric
    hmagnetic hdisplacement hinduction


example {Point Surface : Type}
    (minus plus : SpatialBianisotropicSystem Point)
    (minusEmbedding plusEmbedding : Surface → Point)
    (hfreq : minus.omega = plus.omega)
    (normal : Surface → ComplexSpatialVector)
    (hnormal : forall x, Not (normal x = 0))
    (surfaceCharge : Surface → Complex)
    (surfaceCurrent : Surface → ComplexSpatialVector)
    (surfaceMagneticCharge : Surface → Complex)
    (surfaceMagneticCurrent : Surface → ComplexSpatialVector)
    (helectric :
      forall x,
        crossProduct (normal x)
            (plus.electric (plusEmbedding x) -
              minus.electric (minusEmbedding x)) =
          surfaceMagneticCurrent x)
    (hmagnetic :
      forall x,
        crossProduct (normal x)
            (plus.magnetic (plusEmbedding x) -
              minus.magnetic (minusEmbedding x)) =
          surfaceCurrent x)
    (hdisplacement :
      forall x,
        complexBilinearDot (normal x)
            (plus.displacement (plusEmbedding x) -
              minus.displacement (minusEmbedding x)) =
          surfaceCharge x)
    (hinduction :
      forall x,
        complexBilinearDot (normal x)
            (plus.induction (plusEmbedding x) -
              minus.induction (minusEmbedding x)) =
          surfaceMagneticCharge x) :
    PiecewiseSpatialBianisotropicInterface Point Surface := by
  exact PiecewiseSpatialBianisotropicInterface.ofSurfaceSources
    minus plus minusEmbedding plusEmbedding hfreq normal hnormal
    surfaceCharge surfaceCurrent surfaceMagneticCharge surfaceMagneticCurrent
    helectric hmagnetic hdisplacement hinduction

end
end Examples
end LeanPolar

