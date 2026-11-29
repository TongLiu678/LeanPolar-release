module

public import LeanPolar.Cone.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Convention-fixed Mueller coordinates and covariance map

This file fixes LeanPolar's real `4 x 4` Mueller coordinate type and the
associated `4 x 4` complex covariance map.  The Stokes order is
`(S0, S1, S2, S3)`.  Its Pauli-type basis is

* `sigma0 = [[1, 0], [0, 1]]`,
* `sigma1 = [[1, 0], [0, -1]]`,
* `sigma2 = [[0, 1], [1, 0]]`, and
* `sigma3 = [[0, -i], [i, 0]]`.

Consequently `Stokes.toCoherency` is one half of the corresponding basis
expansion and still satisfies the repository invariant
`S3 = -2 * im(C 0 1)`.

The covariance coordinate map below is the explicit expansion

`H(M) = (1 / 4) * sum_ij M_ij * (sigma_i tensor conj(sigma_j))`

in row-major tensor coordinates.  It is deliberately named
`muellerToCoherency`; positive semidefiniteness of this matrix will be called
*covariance admissibility*, not physicality, passivity, reciprocity or device
realizability.
-/

@[expose] public section

namespace LeanPolar

/-- A real Mueller-coordinate matrix in fixed `(S0,S1,S2,S3)` order. -/
abbrev MuellerMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- Pauli-type basis matching LeanPolar's fixed Stokes convention. -/
noncomputable def stokesPauliBasis (i : Fin 4) : Coherency :=
  ![
    !![(1 : ℂ), 0; 0, 1],
    !![(1 : ℂ), 0; 0, -1],
    !![(0 : ℂ), 1; 1, 0],
    !![(0 : ℂ), -Complex.I; Complex.I, 0]
  ] i

/-- Tensor-product covariance basis in row-major `Fin 4` coordinates.

The second Stokes basis matrix is entrywise conjugated, rather than conjugate
transposed.  This distinction is sign-sensitive for `sigma3`. -/
noncomputable def muellerCovarianceBasis (i j : Fin 4) : ComplexMatrix4 :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.kronecker (stokesPauliBasis i) ((stokesPauliBasis j).map star))

/-- Every matrix in the selected Stokes basis is Hermitian. -/
theorem stokesPauliBasis_isHermitian (i : Fin 4) :
    (stokesPauliBasis i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro row column
  fin_cases i <;> fin_cases row <;> fin_cases column
  all_goals
    apply Complex.ext <;> simp [stokesPauliBasis]

/-- The selected Pauli order and sign reproduce the repository's existing
Stokes-to-coherency map.  In particular, the upper-right contribution of
`S3` is `-i S3 / 2`. -/
theorem stokes_toCoherency_eq_pauli_expansion (s : Stokes) :
    s.toCoherency =
      (1 / 2 : ℝ) •
        (s.s0 • stokesPauliBasis 0 + s.s1 • stokesPauliBasis 1 +
          s.s2 • stokesPauliBasis 2 + s.s3 • stokesPauliBasis 3) := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    apply Complex.ext <;>
      simp [Stokes.toCoherency, stokesPauliBasis] <;> ring

/-- Apply Mueller coordinates to a Stokes vector in the fixed coordinate
order.  No preservation property is asserted by this definition alone. -/
noncomputable def MuellerMatrix.act (M : MuellerMatrix) (s : Stokes) : Stokes :=
  Stokes.coordinates.symm (Matrix.mulVec M (Stokes.coordinates s))

/-- Convention-fixed Mueller-to-covariance coordinate map.

The normalization sends the identity Mueller matrix to
`(1/2) vec(I) vec(I)^H`.  All sixteen entries are written explicitly so the
index order and every `S3`-sensitive sign are visible to review. -/
noncomputable def muellerToCoherency (M : MuellerMatrix) : ComplexMatrix4 :=
  !![
    (((M 0 0 + M 0 1 + M 1 0 + M 1 1) / 4 : ℝ) : ℂ),
      ((M 0 2 + M 1 2 : ℂ) + Complex.I * (M 0 3 + M 1 3 : ℂ)) / 4,
      ((M 2 0 + M 2 1 : ℂ) - Complex.I * (M 3 0 + M 3 1 : ℂ)) / 4,
      ((M 2 2 + M 3 3 : ℂ) + Complex.I * (M 2 3 - M 3 2 : ℂ)) / 4;
    ((M 0 2 + M 1 2 : ℂ) - Complex.I * (M 0 3 + M 1 3 : ℂ)) / 4,
      (((M 0 0 - M 0 1 + M 1 0 - M 1 1) / 4 : ℝ) : ℂ),
      ((M 2 2 - M 3 3 : ℂ) - Complex.I * (M 2 3 + M 3 2 : ℂ)) / 4,
      ((M 2 0 - M 2 1 : ℂ) - Complex.I * (M 3 0 - M 3 1 : ℂ)) / 4;
    ((M 2 0 + M 2 1 : ℂ) + Complex.I * (M 3 0 + M 3 1 : ℂ)) / 4,
      ((M 2 2 - M 3 3 : ℂ) + Complex.I * (M 2 3 + M 3 2 : ℂ)) / 4,
      (((M 0 0 + M 0 1 - M 1 0 - M 1 1) / 4 : ℝ) : ℂ),
      ((M 0 2 - M 1 2 : ℂ) + Complex.I * (M 0 3 - M 1 3 : ℂ)) / 4;
    ((M 2 2 + M 3 3 : ℂ) - Complex.I * (M 2 3 - M 3 2 : ℂ)) / 4,
      ((M 2 0 - M 2 1 : ℂ) + Complex.I * (M 3 0 - M 3 1 : ℂ)) / 4,
      ((M 0 2 - M 1 2 : ℂ) - Complex.I * (M 0 3 - M 1 3 : ℂ)) / 4,
      (((M 0 0 - M 0 1 - M 1 0 + M 1 1) / 4 : ℝ) : ℂ)
  ]

set_option maxHeartbeats 2000000

/-- The explicit sixteen-entry definition is machine-checked against the
Pauli tensor-basis expansion stated in the module documentation. -/
theorem muellerToCoherency_eq_basis_expansion (M : MuellerMatrix) :
    muellerToCoherency M =
      (1 / 4 : ℝ) •
        ∑ i : Fin 4, ∑ j : Fin 4, M i j • muellerCovarianceBasis i j := by
  have hfin3 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    norm_num [muellerToCoherency, muellerCovarianceBasis, stokesPauliBasis,
      Matrix.kronecker, Matrix.reindex_apply, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Fin.sum_univ_succ]
    try rw [hfin3]
    ring

/-- The convention-fixed image of every real Mueller coordinate matrix is
Hermitian. -/
theorem muellerToCoherency_isHermitian (M : MuellerMatrix) :
    (muellerToCoherency M).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro row column
  fin_cases row <;> fin_cases column
  all_goals
    apply Complex.ext <;> simp [muellerToCoherency]

/-- The Mueller covariance coordinate map as a real-linear map. -/
noncomputable def muellerToCoherencyLinear :
    MuellerMatrix →ₗ[ℝ] ComplexMatrix4 where
  toFun := muellerToCoherency
  map_add' left right := by
    ext row column
    fin_cases row <;> fin_cases column
    all_goals
      apply Complex.ext <;>
        simp [muellerToCoherency] <;> ring
  map_smul' scale M := by
    ext row column
    fin_cases row <;> fin_cases column
    all_goals
      apply Complex.ext <;>
        simp [muellerToCoherency] <;> ring

set_option maxHeartbeats 200000

@[simp]
theorem muellerToCoherencyLinear_apply (M : MuellerMatrix) :
    muellerToCoherencyLinear M = muellerToCoherency M := rfl

/-- Coordinate extraction dual to `muellerToCoherency`.

Taking real parts makes this a total function on arbitrary complex matrices.
Its left-inverse theorem below is unconditional on real Mueller inputs; a
right inverse would necessarily restrict the input to Hermitian matrices. -/
noncomputable def coherencyToMueller (H : ComplexMatrix4) : MuellerMatrix :=
  !![
    (H 0 0 + H 1 1 + H 2 2 + H 3 3).re,
      (H 0 0 - H 1 1 + H 2 2 - H 3 3).re,
      (H 0 1 + H 1 0 + H 2 3 + H 3 2).re,
      (-Complex.I * H 0 1 + Complex.I * H 1 0 -
        Complex.I * H 2 3 + Complex.I * H 3 2).re;
    (H 0 0 + H 1 1 - H 2 2 - H 3 3).re,
      (H 0 0 - H 1 1 - H 2 2 + H 3 3).re,
      (H 0 1 + H 1 0 - H 2 3 - H 3 2).re,
      (-Complex.I * H 0 1 + Complex.I * H 1 0 +
        Complex.I * H 2 3 - Complex.I * H 3 2).re;
    (H 0 2 + H 1 3 + H 2 0 + H 3 1).re,
      (H 0 2 - H 1 3 + H 2 0 - H 3 1).re,
      (H 0 3 + H 1 2 + H 2 1 + H 3 0).re,
      (-Complex.I * H 0 3 + Complex.I * H 1 2 -
        Complex.I * H 2 1 + Complex.I * H 3 0).re;
    (Complex.I * H 0 2 + Complex.I * H 1 3 -
        Complex.I * H 2 0 - Complex.I * H 3 1).re,
      (Complex.I * H 0 2 - Complex.I * H 1 3 -
        Complex.I * H 2 0 + Complex.I * H 3 1).re,
      (Complex.I * H 0 3 + Complex.I * H 1 2 -
        Complex.I * H 2 1 - Complex.I * H 3 0).re,
      (H 0 3 - H 1 2 - H 2 1 + H 3 0).re
  ]

/-- The explicit covariance coordinate extraction is a left inverse. -/
@[simp]
theorem coherencyToMueller_muellerToCoherency (M : MuellerMatrix) :
    coherencyToMueller (muellerToCoherency M) = M := by
  ext row column
  fin_cases row <;> fin_cases column
  all_goals
    simp [coherencyToMueller, muellerToCoherency]
    ring

/-- The convention-fixed Mueller covariance map is injective. -/
theorem muellerToCoherency_injective : Function.Injective muellerToCoherency := by
  intro left right h
  simpa only [coherencyToMueller_muellerToCoherency] using
    congrArg coherencyToMueller h

end LeanPolar
