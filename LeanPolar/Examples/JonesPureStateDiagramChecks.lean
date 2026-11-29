module

public import LeanPolar.Jones.PureStateDiagram

@[expose] public section

namespace LeanPolar
namespace JonesPureStateDiagramChecks

/-- Named regression for the pure-state Jones/Mueller commuting square. -/
theorem inducedMueller_pureState_commutes_check (J : JonesMat) (ψ : JonesVec) :
    (inducedMueller J).act (JonesVec.toStokes ψ) =
      JonesVec.toStokes (Matrix.mulVec J ψ) :=
  inducedMueller_pureState_commutes J ψ

/-- A nonzero pure Jones state lies on the Poincare sphere under the repository
normalization. -/
theorem nonzero_pureState_poincareRadiusSq_eq_one
    {ψ : JonesVec} (hψ : ψ ≠ 0) :
    Stokes.poincareRadiusSq (JonesVec.toStokes ψ) = 1 :=
  Stokes.fullyPolarized_poincareRadiusSq_eq_one
    (JonesVec.toStokes_fullyPolarized hψ)

end JonesPureStateDiagramChecks
end LeanPolar
