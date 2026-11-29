module

public import LeanPolar.Verification.ConeEnclosure

/-!
# Finite convex-hull cone certificates

This module lifts deterministic point certificates into certificates for a
nonempty finite convex hull.  The executable certificate contains only the
finite list of vertex certificates.  Its cone and convex-hull interpretation
remain proof-side data supplied by `ConeCertificateSpec`.

The nonempty-list condition is essential: without it, an empty convex hull
would make cone containment vacuous.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

universe u v w

/-- A deterministic point selected by a valid cone certificate.

The selected point is explicit data, rather than a witness obtained with
choice.  This lets a finite certificate assign stable vertices while reusing
the existing certificate soundness interface. -/
structure ConeCertificatePointSpec (State : Type u) (Certificate : Type v)
    (Payload : Type w) [AddCommMonoid State] [SMul ℝ State]
    (decision : ConeCertificateDecision Certificate Payload) where
  certificateSpec : ConeCertificateSpec State Certificate Payload decision
  point : Certificate → State
  point_contains : ∀ {certificate}, decision.Valid certificate →
    certificateSpec.enclosure.Contains (decision.payload certificate)
      (point certificate)

namespace ConeCertificatePointSpec

variable {State : Type u} {Certificate : Type v} {Payload : Type w}
  [AddCommMonoid State] [SMul ℝ State]
  {decision : ConeCertificateDecision Certificate Payload}

/-- The deterministic point selected by a valid certificate belongs to the
advertised cone. -/
theorem point_mem_cone
    (pointSpec : ConeCertificatePointSpec State Certificate Payload decision)
    {certificate : Certificate} (hValid : decision.Valid certificate) :
    pointSpec.point certificate ∈ pointSpec.certificateSpec.enclosure.cone :=
  pointSpec.certificateSpec.enclosure.safe_sound
    (pointSpec.certificateSpec.valid_safe hValid)
    (pointSpec.point_contains hValid)

end ConeCertificatePointSpec

/-- A serialized certificate for the convex hull of finitely many certified
vertices. -/
structure FiniteHullCertificate (VertexCertificate : Type v) where
  vertices : List VertexCertificate

namespace FiniteHullCertificate

variable {State : Type u} {VertexCertificate : Type v} {Payload : Type w}
  [AddCommMonoid State] [Module ℝ State]
  {vertexDecision : ConeCertificateDecision VertexCertificate Payload}

/-- A finite-hull certificate is valid exactly when it has at least one vertex
and every vertex certificate is valid. -/
def Valid (certificate : FiniteHullCertificate VertexCertificate)
    (decision : ConeCertificateDecision VertexCertificate Payload) : Prop :=
  0 < certificate.vertices.length ∧ certificate.vertices.Forall decision.Valid

/-- Decidability of finite-hull validity uses only the component certificate
decision and does not require equality on certificates. -/
def validDecidable
    (decision : ConeCertificateDecision VertexCertificate Payload)
    (certificate : FiniteHullCertificate VertexCertificate) :
    Decidable (certificate.Valid decision) := by
  letI (vertex : VertexCertificate) : Decidable (decision.Valid vertex) :=
    decision.validDecidable vertex
  unfold Valid
  infer_instance

/-- The set of deterministic states selected by the serialized vertex list. -/
def vertexSet
    (pointSpec : ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (certificate : FiniteHullCertificate VertexCertificate) : Set State :=
  {state | ∃ vertex, vertex ∈ certificate.vertices ∧ pointSpec.point vertex = state}

theorem Valid.vertex_valid
    {certificate : FiniteHullCertificate VertexCertificate}
    (hValid : certificate.Valid vertexDecision) {vertex : VertexCertificate}
    (hVertex : vertex ∈ certificate.vertices) :
    vertexDecision.Valid vertex :=
  (List.forall_iff_forall_mem.mp hValid.2) vertex hVertex

/-- A valid certificate has a nonempty selected vertex set. -/
theorem Valid.vertexSet_nonempty
    (pointSpec : ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hValid : certificate.Valid vertexDecision) :
    (certificate.vertexSet pointSpec).Nonempty := by
  cases hVertices : certificate.vertices with
  | nil => simp [FiniteHullCertificate.Valid, hVertices] at hValid
  | cons vertex vertices =>
      refine ⟨pointSpec.point vertex, ?_⟩
      exact ⟨vertex, by simp [hVertices], rfl⟩

/-- Every selected vertex of a valid certificate belongs to the common cone. -/
theorem Valid.vertexSet_subset_cone
    (pointSpec : ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hValid : certificate.Valid vertexDecision) :
    certificate.vertexSet pointSpec ⊆
      pointSpec.certificateSpec.enclosure.cone := by
  intro state hState
  rcases hState with ⟨vertex, hVertex, rfl⟩
  exact pointSpec.point_mem_cone (hValid.vertex_valid hVertex)

/-- The hull represented by a valid finite certificate is nonempty. -/
theorem Valid.convexHull_nonempty
    (pointSpec : ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hValid : certificate.Valid vertexDecision) :
    (convexHull ℝ (certificate.vertexSet pointSpec)).Nonempty :=
  (hValid.vertexSet_nonempty pointSpec).convexHull

/-- Convexity closes the finite certified vertex set inside the common cone. -/
theorem Valid.convexHull_subset_cone
    (pointSpec : ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hValid : certificate.Valid vertexDecision) :
    convexHull ℝ (certificate.vertexSet pointSpec) ⊆
      pointSpec.certificateSpec.enclosure.cone :=
  convexHull_min (hValid.vertexSet_subset_cone pointSpec)
    pointSpec.certificateSpec.enclosure.cone.convex

end FiniteHullCertificate

section FiniteHullDecision

variable {State : Type u} {VertexCertificate : Type v} {Payload : Type w}
  [AddCommMonoid State] [Module ℝ State]

/-- Executable validity decision for a nonempty finite list of valid vertex
certificates. -/
def finiteHullConeCertificateDecision
    (vertexDecision : ConeCertificateDecision VertexCertificate Payload) :
    ConeCertificateDecision (FiniteHullCertificate VertexCertificate)
      (FiniteHullCertificate VertexCertificate) where
  payload := id
  Valid := fun certificate => certificate.Valid vertexDecision
  validDecidable := fun certificate =>
    FiniteHullCertificate.validDecidable vertexDecision certificate
  enclosureDecision :=
    { Safe := fun certificate => certificate.Valid vertexDecision
      safeDecidable := fun certificate =>
        FiniteHullCertificate.validDecidable vertexDecision certificate }

/-- Proof-side enclosure semantics for the finite convex hull. -/
noncomputable def finiteHullConeEnclosureSpec
    {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision) :
    ConeEnclosureSpec State (FiniteHullCertificate VertexCertificate)
      (finiteHullConeCertificateDecision vertexDecision).enclosureDecision where
  cone := pointSpec.certificateSpec.enclosure.cone
  Contains := fun certificate state =>
    state ∈ convexHull ℝ (certificate.vertexSet pointSpec)
  safe_sound := fun hValid hContains =>
    hValid.convexHull_subset_cone pointSpec hContains

/-- Adapter exposing finite-hull validity through the common cone-certificate
specification. -/
noncomputable def finiteHullConeCertificateSpec
    {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision) :
    ConeCertificateSpec State (FiniteHullCertificate VertexCertificate)
      (FiniteHullCertificate VertexCertificate)
      (finiteHullConeCertificateDecision vertexDecision) where
  enclosure := finiteHullConeEnclosureSpec pointSpec
  valid_safe := fun hValid => hValid
  valid_nonempty := fun hValid => hValid.convexHull_nonempty pointSpec

end FiniteHullDecision

namespace FiniteHullCertificateChecker

variable {State : Type u} {VertexCertificate : Type v} {Payload : Type w}
  [AddCommMonoid State] [Module ℝ State]

/-- The finite-hull checker is the shared certificate checker instantiated with
nonempty-list validity. -/
def check (vertexDecision : ConeCertificateDecision VertexCertificate Payload)
    (certificate : FiniteHullCertificate VertexCertificate) : Bool :=
  ConeCertificateChecker.check
    (finiteHullConeCertificateDecision vertexDecision) certificate

theorem check_eq_true_iff
    {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
    {certificate : FiniteHullCertificate VertexCertificate} :
    check vertexDecision certificate = true ↔
      certificate.Valid vertexDecision := by
  exact ConeCertificateChecker.check_eq_true_iff

/-- A successful finite-hull check instantiates the shared certificate kernel
and therefore yields a concrete hull member that lies in the common cone. -/
theorem check_exists_mem_cone_via_common_spec
    {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hCheck : check vertexDecision certificate = true) :
    ∃ state,
      state ∈ convexHull ℝ (certificate.vertexSet pointSpec) ∧
      state ∈ pointSpec.certificateSpec.enclosure.cone :=
  ConeCertificateChecker.exists_mem_cone_of_check
    (spec := finiteHullConeCertificateSpec pointSpec) hCheck

/-- Paper-facing checker theorem: acceptance certifies both non-vacuity and
cone membership for every state in the represented convex hull. -/
theorem check_nonempty_and_all_mem_cone
    {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    {certificate : FiniteHullCertificate VertexCertificate}
    (hCheck : check vertexDecision certificate = true) :
    (convexHull ℝ (certificate.vertexSet pointSpec)).Nonempty ∧
      convexHull ℝ (certificate.vertexSet pointSpec) ⊆
        pointSpec.certificateSpec.enclosure.cone := by
  constructor
  · rcases check_exists_mem_cone_via_common_spec pointSpec hCheck with
      ⟨state, hContains, _⟩
    exact ⟨state, hContains⟩
  · intro state hContains
    exact ConeCertificateChecker.mem_cone_of_check
      (spec := finiteHullConeCertificateSpec pointSpec) hCheck hContains

end FiniteHullCertificateChecker

end Verification

end LeanPolar
