import LeanPolar.Stokes.Cone

namespace LeanPolar.Demo

open scoped ComplexOrder

/-- The canonical Stokes state `(1, 0, 0, 1)` has a positive semidefinite
coherency matrix under LeanPolar's sign convention. -/
theorem rightCircularCoherencyPSD : Stokes.rightCircular.toCoherency.PosSemidef := by
  apply (Stokes.toCoherency_posSemidef_iff Stokes.rightCircular).2
  norm_num [Stokes.Physical, Stokes.rightCircular]

end LeanPolar.Demo

#check LeanPolar.Demo.rightCircularCoherencyPSD
