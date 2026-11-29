module

public import LeanPolar.Basic
public import LeanPolar.Stokes.Mixture

@[expose] public section

namespace LeanPolar

namespace Examples

theorem mixture_of_horizontal_and_vertical_is_physical (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (Stokes.mixture p Stokes.horizontal Stokes.vertical).Physical := by
  apply Stokes.mixture_physical p Stokes.horizontal Stokes.vertical hp0 hp1
  · norm_num [Stokes.horizontal, Stokes.Physical]
  · norm_num [Stokes.vertical, Stokes.Physical]

theorem mixture_endpoints_are_exact :
    Stokes.mixture 0 Stokes.horizontal Stokes.vertical = Stokes.vertical ∧
      Stokes.mixture 1 Stokes.horizontal Stokes.vertical = Stokes.horizontal := by
  exact ⟨Stokes.mixture_zero _ _, Stokes.mixture_one _ _⟩

end Examples

end LeanPolar
