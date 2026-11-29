module

public import LeanPolar.Maxwell.SpatialSpecification
public import LeanPolar.Maxwell.BianisotropicBlock

/-!
# Differential Maxwell residuals for spatial constitutive blocks

This module packages the four frequency-domain Maxwell equations as a
pointwise residual driven by one spatially varying six-dimensional
constitutive block. It proves equivalence with the existing
SpatialBianisotropicSystem equations and remains a specification-level result:
no PDE existence, weak-solution, spectral, or numerical refinement theorem is
claimed.
-/

@[expose] public section

namespace LeanPolar
namespace MaxwellBridge

noncomputable section

/-! ## Generic block constitutive fields -/

/-- The displacement component of a spatial constitutive block action at a
point. -/
def blockDisplacementAt
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (x : Point) : ComplexSpatialVector :=
  (unpackSpatialPair
    ((block x).mulVec (packSpatialPair (electric x) (magnetic x)))).1

/-- The induction component of a spatial constitutive block action at a point. -/
def blockInductionAt
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (x : Point) : ComplexSpatialVector :=
  (unpackSpatialPair
    ((block x).mulVec (packSpatialPair (electric x) (magnetic x)))).2

/-- Field-valued block displacement, used to feed an arbitrary spatial
divergence operator. -/
def blockDisplacementFieldAtPoint
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector) :
    Point -> ComplexSpatialVector :=
  fun y => blockDisplacementAt block electric magnetic y

/-- Field-valued block induction, used to feed an arbitrary spatial divergence
operator. -/
def blockInductionFieldAtPoint
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector) :
    Point -> ComplexSpatialVector :=
  fun y => blockInductionAt block electric magnetic y

/-! ## Pointwise four-equation residual -/
/-- The pointwise Faraday, Ampere, electric-Gauss, and magnetic-Gauss residual
for a spatially varying constitutive block. -/
def blockSpatialMaxwellResidual
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) :=
  ((operators.curl electric x -
      (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x,
    operators.curl magnetic x -
      (current x - (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x)),
   (operators.div (blockDisplacementFieldAtPoint block electric magnetic) x -
      charge x,
    operators.div (blockInductionFieldAtPoint block electric magnetic) x))

/-! ## Operator/source decomposition and kernel characterisation -/

/-- The source-free Maxwell operator associated with a spatial constitutive
block.  The second component uses the sign convention
curl H - i omega D, so that impressed current is an explicit source rather
than being hidden inside the operator. -/
def blockSpatialMaxwellOperator
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (x : Point) :
    (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) :=
  ((operators.curl electric x -
      (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x,
    operators.curl magnetic x +
      (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x),
   (operators.div (blockDisplacementFieldAtPoint block electric magnetic) x,
    operators.div (blockInductionFieldAtPoint block electric magnetic) x))

/-- The four source slots in the operator presentation: Faraday and magnetic
Gauss have zero source, while Ampere and electric Gauss carry current and
charge respectively. -/
def blockSpatialMaxwellSource
    {Point : Type}
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    (ComplexSpatialVector × ComplexSpatialVector) × (ℂ × ℂ) :=
  ((0, current x), (charge x, 0))

/-- The residual is exactly the source-free operator minus its source tuple.
This is the reusable algebraic interface for kernel and source reasoning. -/
theorem blockSpatialMaxwellResidual_eq_operator_sub_source
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators electric magnetic charge current x =
      blockSpatialMaxwellOperator block omega operators electric magnetic x -
        blockSpatialMaxwellSource charge current x := by
  apply Prod.ext
  · apply Prod.ext
    · simp [blockSpatialMaxwellResidual, blockSpatialMaxwellOperator,
        blockSpatialMaxwellSource]
    · simp [blockSpatialMaxwellResidual, blockSpatialMaxwellOperator,
        blockSpatialMaxwellSource, sub_eq_add_neg]
      abel
  · apply Prod.ext <;> simp [blockSpatialMaxwellResidual,
      blockSpatialMaxwellOperator, blockSpatialMaxwellSource]

/-- Zero residual is equivalent to the source-free operator matching the
four-slot source tuple. -/
theorem blockSpatialMaxwellResidual_eq_zero_iff_operator_eq_source
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators electric magnetic charge current x =
        ((0, 0), (0, 0)) ↔
      blockSpatialMaxwellOperator block omega operators electric magnetic x =
        blockSpatialMaxwellSource charge current x := by
  rw [blockSpatialMaxwellResidual_eq_operator_sub_source]
  exact sub_eq_zero

/-- Vanishing of the packed residual is equivalent to the four pointwise
frequency-domain Maxwell equations. -/
theorem blockSpatialMaxwellResidual_eq_zero_iff
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators electric magnetic charge current x =
        ((0, 0), (0, 0)) ↔
      operators.curl electric x =
          (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x ∧
      operators.curl magnetic x =
          current x - (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x ∧
      operators.div (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x ∧
      operators.div (blockInductionFieldAtPoint block electric magnetic) x = 0 := by
  constructor
  · intro h
    have hFaraday := congrArg (fun r => r.1.1) h
    have hAmpere := congrArg (fun r => r.1.2) h
    have hGaussElectric := congrArg (fun r => r.2.1) h
    have hGaussMagnetic := congrArg (fun r => r.2.2) h
    dsimp [blockSpatialMaxwellResidual] at hFaraday hAmpere hGaussElectric hGaussMagnetic
    refine ⟨sub_eq_zero.mp hFaraday, sub_eq_zero.mp hAmpere,
      sub_eq_zero.mp hGaussElectric, ?_⟩
    exact hGaussMagnetic
  · rintro ⟨hFaraday, hAmpere, hGaussElectric, hGaussMagnetic⟩
    apply Prod.ext
    · apply Prod.ext
      · dsimp [blockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr hFaraday
      · dsimp [blockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr hAmpere
    · apply Prod.ext
      · dsimp [blockSpatialMaxwellResidual]
        exact sub_eq_zero.mpr hGaussElectric
      · dsimp [blockSpatialMaxwellResidual]
        exact hGaussMagnetic

/-- The operator/source equation expands back to the four pointwise Maxwell
equations.  This is the kernel characterisation used by later constructors. -/
theorem blockSpatialMaxwellOperator_eq_source_iff
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellOperator block omega operators electric magnetic x =
        blockSpatialMaxwellSource charge current x ↔
      operators.curl electric x =
          (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x ∧
      operators.curl magnetic x =
          current x - (-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x ∧
      operators.div (blockDisplacementFieldAtPoint block electric magnetic) x =
          charge x ∧
      operators.div (blockInductionFieldAtPoint block electric magnetic) x = 0 := by
  rw [← blockSpatialMaxwellResidual_eq_zero_iff_operator_eq_source]
  exact blockSpatialMaxwellResidual_eq_zero_iff block omega operators electric magnetic
    charge current x

/-- A zero-residual spatial block system obeys the frequency-domain
continuity equation, without first packaging the fields as a
SpatialBianisotropicSystem. -/
theorem blockSpatialMaxwellResidual_continuity
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (hresidual :
      ∀ y,
        blockSpatialMaxwellResidual block omega operators electric magnetic
          charge current y = ((0, 0), (0, 0)))
    (x : Point) :
    operators.div current x = (-Complex.I * (omega : ℂ)) * charge x := by
  have hcurl :
      operators.curl magnetic =
        current - (-Complex.I * (omega : ℂ)) •
          blockDisplacementFieldAtPoint block electric magnetic := by
    funext y
    have hAmpere :=
      ((blockSpatialMaxwellResidual_eq_zero_iff block omega operators electric
        magnetic charge current y).1 (hresidual y)).2.1
    simpa [blockDisplacementFieldAtPoint] using hAmpere
  have h := operators.div_curl magnetic x
  rw [hcurl, SpatialBianisotropicSystem.div_sub,
    operators.div_smul] at h
  have hGauss :=
    ((blockSpatialMaxwellResidual_eq_zero_iff block omega operators electric
      magnetic charge current x).1 (hresidual x)).2.2.1
  rw [hGauss] at h
  exact sub_eq_zero.mp h

/-! ## Existing systems as zero-residual witnesses -/

/-- The block action of any existing spatial system recovers its displacement
field at each point. -/
theorem SpatialBianisotropicSystem.blockDisplacementAt_eq
    {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockDisplacementAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.displacement x := by
  have h := congrArg (fun p => (unpackSpatialPair p).1)
    (system.constitutiveBlock_action x).symm
  simpa [blockDisplacementAt, bianisotropicConstitutiveBlockFieldAt, unpackSpatialPair, packSpatialPair] using h

/-- The block action of any existing spatial system recovers its induction
field at each point. -/
theorem SpatialBianisotropicSystem.blockInductionAt_eq
    {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockInductionAt
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic x =
      system.induction x := by
  have h := congrArg (fun p => (unpackSpatialPair p).2)
    (system.constitutiveBlock_action x).symm
  simpa [blockInductionAt, bianisotropicConstitutiveBlockFieldAt, unpackSpatialPair, packSpatialPair] using h

/-- Every existing spatial Maxwell system is a zero of the block residual. -/
theorem SpatialBianisotropicSystem.blockSpatialMaxwellResidual_eq_zero
    {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockSpatialMaxwellResidual
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic
        system.charge system.current x =
      ((0, 0), (0, 0)) := by
  apply (blockSpatialMaxwellResidual_eq_zero_iff
    (fun y =>
      bianisotropicConstitutiveBlock
        (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
    system.omega system.operators system.electric system.magnetic
    system.charge system.current x).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [system.blockInductionAt_eq x]
    exact system.faraday x
  · rw [system.blockDisplacementAt_eq x]
    exact system.ampere x
  · rw [show blockDisplacementFieldAtPoint
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic =
      system.displacement by
        funext y
        exact system.blockDisplacementAt_eq y]
    exact system.gauss_electric x
  · rw [show blockInductionFieldAtPoint
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.electric system.magnetic =
      system.induction by
        funext y
        exact system.blockInductionAt_eq y]
    exact system.gauss_magnetic x

/-! ## Converse construction from a zero block residual -/

/-- Build a complete spatial Maxwell system from a spatially varying
six-dimensional constitutive block and a pointwise zero-residual witness. -/
def SpatialBianisotropicSystem.ofBlockResidual
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hresidual :
      ∀ x,
        blockSpatialMaxwellResidual block omega operators electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    SpatialBianisotropicSystem Point where
  omega := omega
  epsilon := fun x => blockEpsilon (block x)
  mu := fun x => blockMu (block x)
  xi := fun x => blockXi (block x)
  zeta := fun x => blockZeta (block x)
  electric := electric
  magnetic := magnetic
  displacement := blockDisplacementFieldAtPoint block electric magnetic
  induction := blockInductionFieldAtPoint block electric magnetic
  charge := charge
  current := current
  operators := operators
  displacement_eq := by
    intro x
    simpa [blockDisplacementFieldAtPoint, blockDisplacementAt] using
      congrArg Prod.fst
        (block_mulVec_unpack (block x) (electric x) (magnetic x))
  induction_eq := by
    intro x
    simpa [blockInductionFieldAtPoint, blockInductionAt] using
      congrArg Prod.snd
        (block_mulVec_unpack (block x) (electric x) (magnetic x))
  faraday := by
    intro x
    exact
      ((blockSpatialMaxwellResidual_eq_zero_iff
        block omega operators electric magnetic charge current x).1
        (hresidual x)).1
  ampere := by
    intro x
    exact
      ((blockSpatialMaxwellResidual_eq_zero_iff
        block omega operators electric magnetic charge current x).1
        (hresidual x)).2.1
  gauss_electric := by
    intro x
    exact
      ((blockSpatialMaxwellResidual_eq_zero_iff
        block omega operators electric magnetic charge current x).1
        (hresidual x)).2.2.1
  gauss_magnetic := by
    intro x
    exact
      ((blockSpatialMaxwellResidual_eq_zero_iff
        block omega operators electric magnetic charge current x).1
        (hresidual x)).2.2.2

@[simp]
theorem SpatialBianisotropicSystem.ofBlockResidual_omega
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (charge : Point -> ℂ)
    (current : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hresidual :
      ∀ x,
        blockSpatialMaxwellResidual block omega operators electric magnetic
          charge current x = ((0, 0), (0, 0))) :
    (SpatialBianisotropicSystem.ofBlockResidual omega block electric magnetic
      charge current operators hresidual).omega = omega :=
  rfl

/-! ## Manufactured sources in the block presentation -/

/-- Construct a complete spatial Maxwell system directly from a block medium
and a field satisfying Faraday and magnetic Gauss. The remaining sources are
the canonical manufactured charge and current. -/
def SpatialBianisotropicSystem.ofBlockManufacturedSources
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hgaussMagnetic :
      ∀ x, operators.div
        (blockInductionFieldAtPoint block electric magnetic) x = 0) :
    SpatialBianisotropicSystem Point :=
  let displacement := blockDisplacementFieldAtPoint block electric magnetic
  let induction := blockInductionFieldAtPoint block electric magnetic
  let charge := fun x => operators.div displacement x
  let current := fun x =>
    operators.curl magnetic x + (-Complex.I * (omega : ℂ)) • displacement x
  SpatialBianisotropicSystem.ofBlockResidual omega block electric magnetic
    charge current operators (by
      intro x
      apply (blockSpatialMaxwellResidual_eq_zero_iff
        block omega operators electric magnetic charge current x).2
      refine ⟨hfaraday x, ?_, ?_, hgaussMagnetic x⟩
      · dsimp [current, displacement, blockDisplacementFieldAtPoint]
        simp
      · rfl)

@[simp]
theorem SpatialBianisotropicSystem.ofBlockManufacturedSources_omega
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hgaussMagnetic :
      ∀ x, operators.div
        (blockInductionFieldAtPoint block electric magnetic) x = 0) :
    (SpatialBianisotropicSystem.ofBlockManufacturedSources omega block electric
      magnetic operators hfaraday hgaussMagnetic).omega = omega :=
  rfl



/-! ## Source-free block constructor -/

/-- Construct a source-free spatial Maxwell system from a spatial constitutive
block whose Maxwell operator vanishes pointwise. The source slots are fixed to
zero by construction, while the constitutive fields and differential
operators remain arbitrary. -/
def SpatialBianisotropicSystem.ofBlockSourceFreeOperator
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hkernel :
      ∀ x,
        blockSpatialMaxwellOperator block omega operators electric magnetic x =
          ((0, 0), (0, 0))) :
    SpatialBianisotropicSystem Point :=
  SpatialBianisotropicSystem.ofBlockResidual omega block electric magnetic
    (fun _ => 0) (fun _ => 0) operators (by
      intro x
      rw [blockSpatialMaxwellResidual_eq_operator_sub_source]
      have hsource :
          blockSpatialMaxwellSource (fun _ => 0) (fun _ => 0) x =
            ((0, 0), (0, 0)) := by
        simp [blockSpatialMaxwellSource]
      rw [hsource]
      exact sub_eq_zero.mpr (hkernel x))

@[simp]
theorem SpatialBianisotropicSystem.ofBlockSourceFreeOperator_omega
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hkernel :
      ∀ x,
        blockSpatialMaxwellOperator block omega operators electric magnetic x =
          ((0, 0), (0, 0))) :
    (SpatialBianisotropicSystem.ofBlockSourceFreeOperator omega block
      electric magnetic operators hkernel).omega = omega :=
  rfl

/-- The source-free constructor exposes the predicate promised by its name. -/
theorem SpatialBianisotropicSystem.ofBlockSourceFreeOperator_sourceFree
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (hkernel :
      ∀ x,
        blockSpatialMaxwellOperator block omega operators electric magnetic x =
          ((0, 0), (0, 0))) :
    (SpatialBianisotropicSystem.ofBlockSourceFreeOperator omega block
      electric magnetic operators hkernel).SourceFree := by
  refine ⟨?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl

/-- Every existing spatial system satisfies the operator/source equation in
the block presentation. -/
theorem SpatialBianisotropicSystem.blockSpatialMaxwellOperator_eq_source
    {Point : Type}
    (system : SpatialBianisotropicSystem Point) (x : Point) :
    blockSpatialMaxwellOperator
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic x =
      blockSpatialMaxwellSource system.charge system.current x := by
  apply
    (blockSpatialMaxwellResidual_eq_zero_iff_operator_eq_source
      (fun y =>
        bianisotropicConstitutiveBlock
          (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
      system.omega system.operators system.electric system.magnetic
      system.charge system.current x).1
  exact system.blockSpatialMaxwellResidual_eq_zero x

/-- A source-free existing system is a kernel witness for its block Maxwell
operator. -/
theorem SpatialBianisotropicSystem.blockSpatialMaxwellOperator_eq_zero_of_sourceFree
    {Point : Type}
    (system : SpatialBianisotropicSystem Point)
    (hsource : system.SourceFree) (x : Point) :
    blockSpatialMaxwellOperator
        (fun y =>
          bianisotropicConstitutiveBlock
            (system.epsilon y) (system.mu y) (system.xi y) (system.zeta y))
        system.omega system.operators system.electric system.magnetic x =
      ((0, 0), (0, 0)) := by
  rw [system.blockSpatialMaxwellOperator_eq_source x]
  simp [blockSpatialMaxwellSource, hsource.1 x, hsource.2 x]


/-! ## Nonzero-frequency Gauss redundancy -/

/-- At nonzero frequency, Faraday together with the supplied div-curl
identity forces the magnetic Gauss equation for an arbitrary spatial block. -/
theorem blockSpatialMaxwell_derived_gauss_magnetic
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x) :
    ∀ x, operators.div
      (blockInductionFieldAtPoint block electric magnetic) x = 0 := by
  intro x
  have hcurl :
      operators.curl electric =
        (-Complex.I * (omega : ℂ)) • blockInductionFieldAtPoint block electric magnetic := by
    funext y
    simpa [blockInductionFieldAtPoint] using hfaraday y
  have h := operators.div_curl electric x
  rw [hcurl, operators.div_smul] at h
  have hω : (-Complex.I * (omega : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr homega)
  exact (mul_eq_zero.mp h).resolve_left hω

/-- For nonzero frequency, the first three source-free operator equations are
enough to establish the full four-component operator kernel. -/
theorem blockSpatialMaxwellOperator_eq_zero_of_nonzero_frequency
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (electric magnetic : Point -> ComplexSpatialVector)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, operators.curl magnetic x =
        -((-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x))
    (hgaussElectric :
      ∀ x, operators.div
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0)
    (x : Point) :
    blockSpatialMaxwellOperator block omega operators electric magnetic x =
      ((0, 0), (0, 0)) := by
  have hgaussMagnetic :=
    blockSpatialMaxwell_derived_gauss_magnetic block omega operators electric
      magnetic homega hfaraday x
  apply Prod.ext
  · apply Prod.ext
    · dsimp [blockSpatialMaxwellOperator]
      exact sub_eq_zero.mpr (hfaraday x)
    · dsimp [blockSpatialMaxwellOperator]
      rw [hampere x]
      exact neg_add_cancel _
  · apply Prod.ext
    · dsimp [blockSpatialMaxwellOperator]
      exact hgaussElectric x
    · exact hgaussMagnetic

/-- Source-free constructor using the nonzero-frequency redundancy: magnetic
Gauss is derived rather than required as a separate hypothesis. -/
def SpatialBianisotropicSystem.ofBlockSourceFreeOperator_of_nonzero_frequency
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, operators.curl magnetic x =
        -((-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x))
    (hgaussElectric :
      ∀ x, operators.div
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    SpatialBianisotropicSystem Point :=
  SpatialBianisotropicSystem.ofBlockSourceFreeOperator omega block electric
    magnetic operators (by
      intro x
      exact blockSpatialMaxwellOperator_eq_zero_of_nonzero_frequency block omega
        operators electric magnetic homega hfaraday hampere hgaussElectric x)

/-- The nonzero-frequency constructor is source-free by construction. -/
theorem SpatialBianisotropicSystem.ofBlockSourceFreeOperator_of_nonzero_frequency_sourceFree
    {Point : Type} (omega : ℝ)
    (block : Point -> ConstitutiveBlock)
    (electric magnetic : Point -> ComplexSpatialVector)
    (operators : SpatialMaxwellOperators Point)
    (homega : omega ≠ 0)
    (hfaraday :
      ∀ x, operators.curl electric x =
        (-Complex.I * (omega : ℂ)) • blockInductionAt block electric magnetic x)
    (hampere :
      ∀ x, operators.curl magnetic x =
        -((-Complex.I * (omega : ℂ)) • blockDisplacementAt block electric magnetic x))
    (hgaussElectric :
      ∀ x, operators.div
        (blockDisplacementFieldAtPoint block electric magnetic) x = 0) :
    (SpatialBianisotropicSystem.ofBlockSourceFreeOperator_of_nonzero_frequency
      omega block electric magnetic operators homega hfaraday hampere
      hgaussElectric).SourceFree := by
  exact SpatialBianisotropicSystem.ofBlockSourceFreeOperator_sourceFree omega
    block electric magnetic operators (by
      intro x
      exact blockSpatialMaxwellOperator_eq_zero_of_nonzero_frequency block omega
        operators electric magnetic homega hfaraday hampere hgaussElectric x)

/-! ## Linearity of the arbitrary-medium Maxwell residual -/

/-- Packing commutes with a complex linear combination of electric and magnetic
fields. -/
theorem packSpatialPair_linear_combination
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : ComplexSpatialVector) :
    packSpatialPair (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2) =
      a • packSpatialPair electric1 magnetic1 +
        b • packSpatialPair electric2 magnetic2 := by
  funext i
  cases i <;> simp [packSpatialPair]

/-- The displacement extracted from an arbitrary constitutive block is complex
linear in the electric and magnetic fields. -/
theorem blockDisplacementAt_linear_combination
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockDisplacementAt block
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2) x =
      a • blockDisplacementAt block electric1 magnetic1 x +
        b • blockDisplacementAt block electric2 magnetic2 x := by
  have hpack :
      packSpatialPair ((a • electric1 + b • electric2) x)
          ((a • magnetic1 + b • magnetic2) x) =
        a • packSpatialPair (electric1 x) (magnetic1 x) +
          b • packSpatialPair (electric2 x) (magnetic2 x) := by
    simpa only [Pi.add_apply, Pi.smul_apply] using
      packSpatialPair_linear_combination a b (electric1 x) (electric2 x)
        (magnetic1 x) (magnetic2 x)
  unfold blockDisplacementAt
  rw [hpack, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  funext i
  simp [unpackSpatialPair]

/-- The magnetic-induction component extracted from an arbitrary constitutive
block is complex linear in the electric and magnetic fields. -/
theorem blockInductionAt_linear_combination
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockInductionAt block
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2) x =
      a • blockInductionAt block electric1 magnetic1 x +
        b • blockInductionAt block electric2 magnetic2 x := by
  have hpack :
      packSpatialPair ((a • electric1 + b • electric2) x)
          ((a • magnetic1 + b • magnetic2) x) =
        a • packSpatialPair (electric1 x) (magnetic1 x) +
          b • packSpatialPair (electric2 x) (magnetic2 x) := by
    simpa only [Pi.add_apply, Pi.smul_apply] using
      packSpatialPair_linear_combination a b (electric1 x) (electric2 x)
        (magnetic1 x) (magnetic2 x)
  unfold blockInductionAt
  rw [hpack, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  funext i
  simp [unpackSpatialPair]

/-- The full arbitrary-medium Maxwell residual is complex linear in fields and
sources when the constitutive block, frequency, and differential operators are
held fixed. -/
theorem blockSpatialMaxwellResidual_linear_combination
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (charge1 charge2 : Point -> Complex)
    (current1 current2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellResidual block omega operators
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2)
        (a • charge1 + b • charge2)
        (a • current1 + b • current2) x =
      a • blockSpatialMaxwellResidual block omega operators
          electric1 magnetic1 charge1 current1 x +
        b • blockSpatialMaxwellResidual block omega operators
          electric2 magnetic2 charge2 current2 x := by
  have hcurlE :
      operators.curl (a • electric1 + b • electric2) x =
        a • operators.curl electric1 x + b • operators.curl electric2 x := by
    rw [operators.curl_add, operators.curl_smul, operators.curl_smul]
  have hcurlH :
      operators.curl (a • magnetic1 + b • magnetic2) x =
        a • operators.curl magnetic1 x + b • operators.curl magnetic2 x := by
    rw [operators.curl_add, operators.curl_smul, operators.curl_smul]
  have hdisp :
      blockDisplacementAt block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) x =
        a • blockDisplacementAt block electric1 magnetic1 x +
          b • blockDisplacementAt block electric2 magnetic2 x := by
    exact blockDisplacementAt_linear_combination block a b electric1 electric2
      magnetic1 magnetic2 x
  have hind :
      blockInductionAt block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) x =
        a • blockInductionAt block electric1 magnetic1 x +
          b • blockInductionAt block electric2 magnetic2 x := by
    exact blockInductionAt_linear_combination block a b electric1 electric2
      magnetic1 magnetic2 x
  have hdispField :
      blockDisplacementFieldAtPoint block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) =
        a • blockDisplacementFieldAtPoint block electric1 magnetic1 +
          b • blockDisplacementFieldAtPoint block electric2 magnetic2 := by
    funext y
    exact blockDisplacementAt_linear_combination block a b electric1 electric2
      magnetic1 magnetic2 y
  have hindField :
      blockInductionFieldAtPoint block
          (a • electric1 + b • electric2)
          (a • magnetic1 + b • magnetic2) =
        a • blockInductionFieldAtPoint block electric1 magnetic1 +
          b • blockInductionFieldAtPoint block electric2 magnetic2 := by
    funext y
    exact blockInductionAt_linear_combination block a b electric1 electric2
      magnetic1 magnetic2 y
  have hdivD :
      operators.div
          (blockDisplacementFieldAtPoint block
            (a • electric1 + b • electric2)
            (a • magnetic1 + b • magnetic2)) x =
        a * operators.div (blockDisplacementFieldAtPoint block electric1 magnetic1) x +
          b * operators.div (blockDisplacementFieldAtPoint block electric2 magnetic2) x := by
    rw [hdispField, operators.div_add, operators.div_smul, operators.div_smul]
  have hdivB :
      operators.div
          (blockInductionFieldAtPoint block
            (a • electric1 + b • electric2)
            (a • magnetic1 + b • magnetic2)) x =
        a * operators.div (blockInductionFieldAtPoint block electric1 magnetic1) x +
          b * operators.div (blockInductionFieldAtPoint block electric2 magnetic2) x := by
    rw [hindField, operators.div_add, operators.div_smul, operators.div_smul]
  unfold blockSpatialMaxwellResidual
  rw [hcurlE, hcurlH, hdisp, hind, hdivD, hdivB]
  apply Prod.ext
  · apply Prod.ext
    · funext i
      simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · funext i
      simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
  · apply Prod.ext
    · simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring
    · simp [Pi.add_apply, Pi.smul_apply, sub_eq_add_neg,
        smul_smul, mul_comm, mul_left_comm, mul_assoc] <;> ring

/-- The source-free block Maxwell operator is complex linear in the fields. -/
theorem blockSpatialMaxwellOperator_linear_combination
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellOperator block omega operators
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2) x =
      a • blockSpatialMaxwellOperator block omega operators
          electric1 magnetic1 x +
        b • blockSpatialMaxwellOperator block omega operators
          electric2 magnetic2 x := by
  have h :=
    blockSpatialMaxwellResidual_linear_combination block omega operators a b
      electric1 electric2 magnetic1 magnetic2
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) x
  simpa [blockSpatialMaxwellResidual, blockSpatialMaxwellOperator,
    blockSpatialMaxwellSource, sub_eq_add_neg, smul_add] using h

/-- The source tuple is complex linear in charge and current fields. -/
theorem blockSpatialMaxwellSource_linear_combination
    {Point : Type}
    (a b : Complex)
    (charge1 charge2 : Point -> Complex)
    (current1 current2 : Point -> ComplexSpatialVector)
    (x : Point) :
    blockSpatialMaxwellSource
        (a • charge1 + b • charge2)
        (a • current1 + b • current2) x =
      a • blockSpatialMaxwellSource charge1 current1 x +
        b • blockSpatialMaxwellSource charge2 current2 x := by
  apply Prod.ext
  · apply Prod.ext <;> simp [blockSpatialMaxwellSource, Pi.add_apply, Pi.smul_apply]
  · apply Prod.ext <;> simp [blockSpatialMaxwellSource, Pi.add_apply, Pi.smul_apply]

/-- Two exact solutions of the same arbitrary-medium Maxwell specification
remain an exact solution after any complex linear superposition. -/
theorem blockSpatialMaxwellResidual_eq_zero_of_linear_combination
    {Point : Type}
    (block : Point -> ConstitutiveBlock)
    (omega : ℝ)
    (operators : SpatialMaxwellOperators Point)
    (a b : Complex)
    (electric1 electric2 magnetic1 magnetic2 : Point -> ComplexSpatialVector)
    (charge1 charge2 : Point -> Complex)
    (current1 current2 : Point -> ComplexSpatialVector)
    (x : Point)
    (h1 :
      blockSpatialMaxwellResidual block omega operators
          electric1 magnetic1 charge1 current1 x = ((0, 0), (0, 0)))
    (h2 :
      blockSpatialMaxwellResidual block omega operators
          electric2 magnetic2 charge2 current2 x = ((0, 0), (0, 0))) :
    blockSpatialMaxwellResidual block omega operators
        (a • electric1 + b • electric2)
        (a • magnetic1 + b • magnetic2)
        (a • charge1 + b • charge2)
        (a • current1 + b • current2) x = ((0, 0), (0, 0)) := by
  rw [blockSpatialMaxwellResidual_linear_combination block omega operators a b
    electric1 electric2 magnetic1 magnetic2 charge1 charge2 current1 current2 x,
    h1, h2]
  simp
end
end MaxwellBridge
end LeanPolar
