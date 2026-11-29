module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Data.Real.Basic

/-!
# Generic checked enclosures for convex cones

An enclosure specification separates four ingredients: a bundled cone, the
meaning of a state being inside an enclosure, a decidable safety predicate on
the enclosure, and the proof that safety entails cone membership for every
enclosed state.  Certificate producers remain untrusted; only the small
Boolean decision and the supplied soundness theorem are reused downstream.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

universe u v w

/-- Executable part of an enclosure checker.  It is deliberately separated
from the proof-only real cone so native evaluation does not inherit
noncomputable geometry. -/
structure ConeEnclosureDecision (Box : Type v) where
  Safe : Box → Prop
  safeDecidable : ∀ box, Decidable (Safe box)

/-- Reusable soundness interface connecting an executable enclosure decision
to a bundled convex cone. -/
structure ConeEnclosureSpec (State : Type u) (Box : Type v)
    [AddCommMonoid State] [SMul ℝ State]
    (decision : ConeEnclosureDecision Box) where
  cone : ConvexCone ℝ State
  Contains : Box → State → Prop
  safe_sound : ∀ {box state}, decision.Safe box → Contains box state → state ∈ cone

/-- Executable projection from a complete serialized certificate to the
payload checked by a cone-enclosure decision. -/
structure ConeCertificateDecision (Certificate : Type v) (Payload : Type w) where
  payload : Certificate → Payload
  Valid : Certificate → Prop
  validDecidable : ∀ certificate, Decidable (Valid certificate)
  enclosureDecision : ConeEnclosureDecision Payload

/-- Proof adapter from a complete certificate to an enclosure specification.

This layer deliberately requires both safety and a concrete enclosure member.
The latter prevents a successful certificate check from deriving its cone
claim only vacuously from an empty enclosure.  The executable decision is a
parameter so native checking does not depend on the noncomputable cone. -/
structure ConeCertificateSpec (State : Type u) (Certificate : Type v)
    (Payload : Type w) [AddCommMonoid State] [SMul ℝ State]
    (decision : ConeCertificateDecision Certificate Payload) where
  enclosure : ConeEnclosureSpec State Payload decision.enclosureDecision
  valid_safe : ∀ {certificate}, decision.Valid certificate →
    decision.enclosureDecision.Safe (decision.payload certificate)
  valid_nonempty : ∀ {certificate}, decision.Valid certificate →
    ∃ state, enclosure.Contains (decision.payload certificate) state

namespace ConeEnclosureChecker

variable {State : Type u} {Box : Type v}
  [AddCommMonoid State] [SMul ℝ State]

/-- Total Boolean checker for the safety predicate supplied by a cone
enclosure specification. -/
def check (decision : ConeEnclosureDecision Box) (box : Box) : Bool :=
  @decide (decision.Safe box) (decision.safeDecidable box)

theorem check_eq_true_iff {decision : ConeEnclosureDecision Box} {box : Box} :
    check decision box = true ↔ decision.Safe box := by
  simp [check]

theorem check_sound {decision : ConeEnclosureDecision Box}
    {spec : ConeEnclosureSpec State Box decision} {box : Box}
    (hCheck : check decision box = true) {state : State}
    (hContains : spec.Contains box state) :
    state ∈ spec.cone :=
  spec.safe_sound (check_eq_true_iff.mp hCheck) hContains

end ConeEnclosureChecker

namespace ConeCertificateChecker

variable {State : Type u} {Certificate : Type v} {Payload : Type w}
  [AddCommMonoid State] [SMul ℝ State]

/-- Total Boolean checker for a complete cone certificate. -/
def check (decision : ConeCertificateDecision Certificate Payload)
    (certificate : Certificate) : Bool :=
  @decide (decision.Valid certificate) (decision.validDecidable certificate)

theorem check_eq_true_iff
    {decision : ConeCertificateDecision Certificate Payload}
    {certificate : Certificate} :
    check decision certificate = true ↔ decision.Valid certificate := by
  simp [check]

theorem valid_of_check
    {decision : ConeCertificateDecision Certificate Payload}
    {certificate : Certificate}
    (hCheck : check decision certificate = true) :
    decision.Valid certificate :=
  check_eq_true_iff.mp hCheck

/-- A successful full-certificate check and enclosure membership imply cone
membership through the shared enclosure kernel. -/
theorem mem_cone_of_check
    {decision : ConeCertificateDecision Certificate Payload}
    {spec : ConeCertificateSpec State Certificate Payload decision}
    {certificate : Certificate}
    (hCheck : check decision certificate = true) {state : State}
    (hContains : spec.enclosure.Contains (decision.payload certificate) state) :
    state ∈ spec.enclosure.cone := by
  apply spec.enclosure.safe_sound
  · exact spec.valid_safe (valid_of_check hCheck)
  · exact hContains

/-- A successful full-certificate check also produces a non-vacuity witness. -/
theorem nonempty_of_check
    {decision : ConeCertificateDecision Certificate Payload}
    {spec : ConeCertificateSpec State Certificate Payload decision}
    {certificate : Certificate}
    (hCheck : check decision certificate = true) :
    ∃ state, spec.enclosure.Contains (decision.payload certificate) state :=
  spec.valid_nonempty (valid_of_check hCheck)

/-- A successful complete-certificate check yields a concrete enclosed state
that belongs to the advertised cone.  This packages soundness and
non-vacuity in the form most downstream clients need. -/
theorem exists_mem_cone_of_check
    {decision : ConeCertificateDecision Certificate Payload}
    {spec : ConeCertificateSpec State Certificate Payload decision}
    {certificate : Certificate}
    (hCheck : check decision certificate = true) :
    ∃ state,
      spec.enclosure.Contains (decision.payload certificate) state ∧
      state ∈ spec.enclosure.cone := by
  rcases nonempty_of_check (spec := spec) hCheck with ⟨state, hContains⟩
  exact ⟨state, hContains, mem_cone_of_check (spec := spec) hCheck hContains⟩

end ConeCertificateChecker

end Verification

end LeanPolar
