module

import LeanPolar.Jones.RankOne

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

example (ψ : JonesVec) (hψ : ψ ≠ 0) :
    ψ.toCoherency.rank = 1 :=
  JonesVec.toCoherency_matrix_rank_eq_one ψ hψ

example (C : Coherency) :
    C.IsJonesRankOne ↔
      C.PosSemidef ∧ Matrix.det C = 0 ∧ C ≠ 0 :=
  Coherency.isJonesRankOne_iff_posSemidef_det_eq_zero C

end LeanPolar
