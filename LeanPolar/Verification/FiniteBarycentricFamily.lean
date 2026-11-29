module

public import LeanPolar.Verification.FiniteHullCertificate
public import Mathlib.Analysis.Convex.Combination

/-!
# Finite barycentric families over certified vertices

This module connects a parameterized barycentric family to the finite convex-hull
certificate kernel.  A family supplies explicit barycentric weights for the
ordered vertex list: every weight is nonnegative and the weights sum to one.
The represented state is therefore in the convex hull of the selected
vertices, and a valid finite-hull certificate places every family member in
the common cone.

This is deliberately the small, dimension-generic bridge.  It does not assert
that the dependence on the parameter is affine.  Enumerating the
`2 ^ n` corners of a particular parameter box, and deriving its barycentric
weights from interval coordinates, belongs in a separate adapter.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

universe u v w x

/-- Explicit barycentric coordinates over the ordered vertices stored in a
finite-hull certificate.

The nonempty condition is recorded even though it also follows indirectly
from `sum_eq_one`; keeping it explicit prevents an empty family from being
presented as a meaningful affine parameterization. -/
structure FiniteBarycentricCoordinates
    (VertexCertificate : Type v)
    (certificate : FiniteHullCertificate VertexCertificate) where
  vertices_nonempty : 0 < certificate.vertices.length
  weight : Fin certificate.vertices.length → ℝ
  weight_nonnegative : ∀ index, 0 ≤ weight index
  weight_sum_eq_one : ∑ index, weight index = 1

namespace FiniteBarycentricCoordinates

variable {State : Type u} {VertexCertificate : Type v} {Payload : Type w}
  [AddCommGroup State] [Module ℝ State]
  {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
  {certificate : FiniteHullCertificate VertexCertificate}

/-- The state represented by explicit barycentric coordinates over the
certificate's deterministic vertex points. -/
def point
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (coordinates : FiniteBarycentricCoordinates VertexCertificate certificate) :
    State :=
  ∑ index, coordinates.weight index •
    pointSpec.point (certificate.vertices.get index)

/-- Each indexed point used by the affine combination is one of the selected
vertices of the finite-hull certificate. -/
theorem indexedPoint_mem_vertexSet
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (index : Fin certificate.vertices.length) :
    pointSpec.point (certificate.vertices.get index) ∈
      certificate.vertexSet pointSpec := by
  exact ⟨certificate.vertices.get index, List.get_mem _ _, rfl⟩

/-- The explicit affine combination belongs to the convex hull of the
certificate's selected vertices. -/
theorem point_mem_convexHull
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (coordinates : FiniteBarycentricCoordinates VertexCertificate certificate) :
    coordinates.point pointSpec ∈
      convexHull ℝ (certificate.vertexSet pointSpec) := by
  apply mem_convexHull_of_exists_fintype
      coordinates.weight
      (fun index => pointSpec.point (certificate.vertices.get index))
  · exact coordinates.weight_nonnegative
  · exact coordinates.weight_sum_eq_one
  · exact indexedPoint_mem_vertexSet (certificate := certificate) pointSpec
  · rfl

/-- A valid finite-hull certificate lifts the barycentric hull statement to
membership in the common cone. -/
theorem point_mem_cone
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (coordinates : FiniteBarycentricCoordinates VertexCertificate certificate)
    (hValid : certificate.Valid vertexDecision) :
    coordinates.point pointSpec ∈
      pointSpec.certificateSpec.enclosure.cone :=
  hValid.convexHull_subset_cone pointSpec
    (coordinates.point_mem_convexHull pointSpec)

/-- The executable finite-hull checker yields the same whole-family cone
guarantee for any supplied barycentric coordinates. -/
theorem point_mem_cone_of_check
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
    (coordinates : FiniteBarycentricCoordinates VertexCertificate certificate)
    (hCheck :
      FiniteHullCertificateChecker.check vertexDecision certificate = true) :
    coordinates.point pointSpec ∈
      pointSpec.certificateSpec.enclosure.cone := by
  exact ConeCertificateChecker.mem_cone_of_check
    (spec := finiteHullConeCertificateSpec pointSpec) hCheck
    (coordinates.point_mem_convexHull pointSpec)

end FiniteBarycentricCoordinates

/-- A parameterized family represented by barycentric coordinates over one
fixed finite-hull certificate.  No affine law in the parameter is assumed;
the parameter type and the ambient state dimension are unrestricted. -/
structure FiniteBarycentricFamily
    (Parameter : Type x) (VertexCertificate : Type v)
    (certificate : FiniteHullCertificate VertexCertificate) where
  coordinates : Parameter →
    FiniteBarycentricCoordinates VertexCertificate certificate

namespace FiniteBarycentricFamily

variable {State : Type u} {VertexCertificate : Type v} {Payload : Type w}
  {Parameter : Type x}
  [AddCommGroup State] [Module ℝ State]
  {vertexDecision : ConeCertificateDecision VertexCertificate Payload}
  {certificate : FiniteHullCertificate VertexCertificate}

/-- Evaluation of a parameterized barycentric family. -/
def point
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
      (family : FiniteBarycentricFamily Parameter VertexCertificate certificate)
    (parameter : Parameter) : State :=
  (family.coordinates parameter).point pointSpec

/-- Every parameter value lies in the finite convex hull represented by the
family's fixed certificate. -/
theorem point_mem_convexHull
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
      (family : FiniteBarycentricFamily Parameter VertexCertificate certificate)
    (parameter : Parameter) :
    family.point pointSpec parameter ∈
      convexHull ℝ (certificate.vertexSet pointSpec) :=
  (family.coordinates parameter).point_mem_convexHull pointSpec

/-- Validity of the shared vertex certificate proves cone membership for the
entire parameterized barycentric family. -/
theorem all_points_mem_cone
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
      (family : FiniteBarycentricFamily Parameter VertexCertificate certificate)
    (hValid : certificate.Valid vertexDecision) :
    ∀ parameter, family.point pointSpec parameter ∈
      pointSpec.certificateSpec.enclosure.cone := by
  intro parameter
  exact (family.coordinates parameter).point_mem_cone pointSpec hValid

/-- Checker-facing version of the whole-family cone theorem. -/
theorem all_points_mem_cone_of_check
    (pointSpec :
      ConeCertificatePointSpec State VertexCertificate Payload vertexDecision)
      (family : FiniteBarycentricFamily Parameter VertexCertificate certificate)
    (hCheck :
      FiniteHullCertificateChecker.check vertexDecision certificate = true) :
    ∀ parameter, family.point pointSpec parameter ∈
      pointSpec.certificateSpec.enclosure.cone := by
  intro parameter
  exact (family.coordinates parameter).point_mem_cone_of_check pointSpec hCheck

end FiniteBarycentricFamily

end Verification

end LeanPolar
