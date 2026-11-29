module

public import LeanPolar.Verification.FiniteHullCertificate

/-!
# Pullbacks of common cone certificates

This module reindexes an existing cone certificate along an arbitrary map
`f : Index → Certificate`.  The new certificate decision checks exactly the
underlying certificate `f index`; its payload and validity predicates are
therefore inherited pointwise.  The enclosure decision, cone, enclosure
semantics, and soundness proofs are reused without modification.

The construction is useful when a finite parameterization has a convenient
index type (for example Boolean unit-box corners), while the actual checked
vertices are Stokes or Mueller certificates.  It introduces neither choice
nor a new trust assumption.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

universe u v w x

namespace ConeCertificateDecision

/-- Reindex a complete certificate decision along `f`.

Validity and payload extraction are evaluated on `f index`.  The executable
enclosure decision is definitionally the original one. -/
def comap {Certificate : Type v} {Payload : Type w} {Index : Type x}
    (decision : ConeCertificateDecision Certificate Payload)
    (f : Index → Certificate) :
    ConeCertificateDecision Index Payload where
  payload := fun index => decision.payload (f index)
  Valid := fun index => decision.Valid (f index)
  validDecidable := fun index => decision.validDecidable (f index)
  enclosureDecision := decision.enclosureDecision

@[simp] theorem comap_payload
    {Certificate : Type v} {Payload : Type w} {Index : Type x}
    (decision : ConeCertificateDecision Certificate Payload)
    (f : Index → Certificate) (index : Index) :
    (decision.comap f).payload index = decision.payload (f index) := rfl

@[simp] theorem comap_valid
    {Certificate : Type v} {Payload : Type w} {Index : Type x}
    (decision : ConeCertificateDecision Certificate Payload)
    (f : Index → Certificate) (index : Index) :
    (decision.comap f).Valid index ↔ decision.Valid (f index) := Iff.rfl

@[simp] theorem comap_enclosureDecision
    {Certificate : Type v} {Payload : Type w} {Index : Type x}
    (decision : ConeCertificateDecision Certificate Payload)
    (f : Index → Certificate) :
    (decision.comap f).enclosureDecision = decision.enclosureDecision := rfl

end ConeCertificateDecision

namespace ConeCertificateSpec

variable {State : Type u} {Certificate : Type v} {Payload : Type w}
  {Index : Type x} [AddCommMonoid State] [SMul ℝ State]
  {decision : ConeCertificateDecision Certificate Payload}

/-- Pull a proof-side certificate specification back along `f`.

The enclosure object itself is reused, so both the advertised cone and the
meaning of payload containment remain definitionally unchanged. -/
def comap (spec : ConeCertificateSpec State Certificate Payload decision)
    (f : Index → Certificate) :
    ConeCertificateSpec State Index Payload (decision.comap f) where
  enclosure := spec.enclosure
  valid_safe := fun hValid => spec.valid_safe hValid
  valid_nonempty := fun hValid => spec.valid_nonempty hValid

@[simp] theorem comap_cone
    (spec : ConeCertificateSpec State Certificate Payload decision)
    (f : Index → Certificate) :
    (spec.comap f).enclosure.cone = spec.enclosure.cone := rfl

@[simp] theorem comap_contains
    (spec : ConeCertificateSpec State Certificate Payload decision)
    (f : Index → Certificate) (payload : Payload) (state : State) :
    (spec.comap f).enclosure.Contains payload state ↔
      spec.enclosure.Contains payload state := Iff.rfl

end ConeCertificateSpec

namespace ConeCertificatePointSpec

variable {State : Type u} {Certificate : Type v} {Payload : Type w}
  {Index : Type x} [AddCommMonoid State] [SMul ℝ State]
  {decision : ConeCertificateDecision Certificate Payload}

/-- Pull a deterministic certified-point selection back along `f`.

The selected point at `index` is exactly the original point selected by the
checked certificate `f index`.  Point containment and cone soundness are
reused from the original point specification. -/
def comap
    (pointSpec : ConeCertificatePointSpec State Certificate Payload decision)
    (f : Index → Certificate) :
    ConeCertificatePointSpec State Index Payload (decision.comap f) where
  certificateSpec := pointSpec.certificateSpec.comap f
  point := fun index => pointSpec.point (f index)
  point_contains := fun hValid => pointSpec.point_contains hValid

@[simp] theorem comap_point
    (pointSpec : ConeCertificatePointSpec State Certificate Payload decision)
    (f : Index → Certificate) (index : Index) :
    (pointSpec.comap f).point index = pointSpec.point (f index) := rfl

end ConeCertificatePointSpec

end Verification

end LeanPolar
