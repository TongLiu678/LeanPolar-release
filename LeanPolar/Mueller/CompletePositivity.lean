module

public import LeanPolar.Mueller.Ensemble
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order

/-!
# A Kraus-style complete-positivity interface

The finite Jones ensemble in `Mueller.Ensemble` is the optical analogue of a
finite Kraus family.  This file makes the corresponding complete-positivity
claim explicit instead of silently calling covariance-PSD admissibility
"complete physicality".

For every auxiliary finite dimension `n`, a Jones member is lifted to
`J ⊗ Iₙ`; a positive semidefinite block matrix is conjugated by each lift and
the results are summed.  The resulting predicate is a concrete, executable
finite-dimensional CP witness.  It proves positivity at every auxiliary
dimension, but it deliberately says nothing about passivity, gain bounds,
reciprocity, dispersion, or realization by a specified laboratory device.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace MuellerEnsemble

/-- Lift a Jones operator to a signal space with an `n`-dimensional auxiliary
factor.  The auxiliary factor is untouched. -/
noncomputable def krausLift (J : JonesMat) (n : ℕ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.kronecker J (1 : Matrix (Fin n) (Fin n) ℂ)

@[simp]
theorem krausLift_apply (J : JonesMat) (n : ℕ)
    (i k : Fin 2) (a b : Fin n) :
    krausLift J n (i, a) (k, b) = J i k * if a = b then 1 else 0 := by
  simp [krausLift, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-! The following is the finite Kraus extension of a coherency map. -/

/- The auxiliary-space action associated with a four-term Jones ensemble. -/
noncomputable def krausExtension (K : JonesEnsemble) (n : ℕ)
    (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  ∑ i, krausLift (K i) n * C * (krausLift (K i) n).conjTranspose

/- A concrete all-auxiliary-dimensions complete-positivity predicate. -/
def KrausCompletelyPositive (K : JonesEnsemble) : Prop :=
  ∀ (n : ℕ) (C : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ),
    C.PosSemidef → (krausExtension K n C).PosSemidef

/- Every finite Jones ensemble has a Kraus complete-positivity witness. -/
theorem finiteJonesEnsemble_krausCompletelyPositive (K : JonesEnsemble) :
    KrausCompletelyPositive K := by
  intro n C hC
  unfold krausExtension
  exact Matrix.posSemidef_sum Finset.univ (fun i _ =>
    hC.mul_mul_conjTranspose_same (krausLift (K i) n))

/- The zero auxiliary dimension is included in the same definition; no
special case is hidden in the complete-positivity predicate. -/
theorem finiteJonesEnsemble_krausCompletelyPositive_zero (K : JonesEnsemble) :
    (krausExtension K 0 (0 : Matrix (Fin 2 × Fin 0) (Fin 2 × Fin 0) ℂ)).PosSemidef := by
  exact finiteJonesEnsemble_krausCompletelyPositive K 0 _ (by
    exact Matrix.PosSemidef.zero)

end MuellerEnsemble

end LeanPolar
