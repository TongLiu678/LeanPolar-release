module

public import LeanPolar.Stokes.Cone
public import LeanPolar.Stokes.VectorSpace
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bundled Stokes and coherency cones

LeanPolar reuses Mathlib's `ConvexCone`.  The physical Stokes cone is defined
as the preimage of the Hermitian positive-semidefinite coherency cone under the
real-linear Stokes-to-coherency map.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

/-- Dimension-generic Hermitian positive-semidefinite complex matrices,
bundled as a real convex cone.  This is also the mathematical target needed by
a future convention-fixed Mueller-to-coherency map; no such Mueller map is
asserted here. -/
noncomputable def hermitianMatrixPSDCone (n : Type) [Fintype n] :
    ConvexCone ℝ (Matrix n n ℂ) where
  carrier := {C | C.PosSemidef}
  smul_mem' _scale hScale _ hPSD := hPSD.smul hScale.le
  add_mem' _ hLeft _ hRight := hLeft.add hRight

@[simp]
theorem mem_hermitianMatrixPSDCone {n : Type} [Fintype n]
    {C : Matrix n n ℂ} :
    C ∈ hermitianMatrixPSDCone n ↔ C.PosSemidef := Iff.rfl

/-- Four-dimensional complex matrix space.  LeanPolar reserves this
as the codomain for a later, convention-explicit Mueller coherency map. -/
abbrev ComplexMatrix4 := Matrix (Fin 4) (Fin 4) ℂ

/-- PSD target cone for four-dimensional coherency matrices.  Membership here
alone must not be described as Mueller physicality until the missing
Mueller-to-coherency map and its convention theorems are implemented. -/
noncomputable abbrev hermitianPSDCone4 : ConvexCone ℝ ComplexMatrix4 :=
  hermitianMatrixPSDCone (Fin 4)

@[simp]
theorem mem_hermitianPSDCone4 {C : ComplexMatrix4} :
    C ∈ hermitianPSDCone4 ↔ C.PosSemidef := Iff.rfl

/-- Hermitian positive-semidefinite `2 × 2` coherency matrices, bundled as a
real convex cone. -/
noncomputable def coherencyPSDCone : ConvexCone ℝ Coherency :=
  hermitianMatrixPSDCone (Fin 2)

@[simp]
theorem mem_coherencyPSDCone {C : Coherency} :
    C ∈ coherencyPSDCone ↔ C.PosSemidef := Iff.rfl

/-- The physical Stokes cone, definitionally obtained by pulling the PSD cone
back through `Stokes.toCoherencyLinear`. -/
noncomputable def stokesPhysicalCone : ConvexCone ℝ Stokes :=
  coherencyPSDCone.comap Stokes.toCoherencyLinear

@[simp]
theorem mem_stokesPhysicalCone {s : Stokes} :
    s ∈ stokesPhysicalCone ↔ s.Physical := by
  change s.toCoherency.PosSemidef ↔ s.Physical
  exact Stokes.toCoherency_posSemidef_iff s

theorem toCoherency_mem_iff {s : Stokes} :
    Stokes.toCoherencyLinear s ∈ coherencyPSDCone ↔
      s ∈ stokesPhysicalCone := Iff.rfl

end LeanPolar
