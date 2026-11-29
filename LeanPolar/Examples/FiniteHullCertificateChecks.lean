module

public import LeanPolar.Verification.FiniteHullCertificate
public meta import LeanPolar.Verification.FiniteHullCertificate

/-!
# Small executable checks for finite-hull cone certificates

The fixture uses the top cone so the examples isolate the generic finite-hull
checker behavior: an empty vertex list is rejected, while a valid singleton is
accepted and receives the common nonempty-hull/cone-membership theorem.
-/

@[expose] public section

namespace LeanPolar

namespace Examples

open Verification

private def tinyPoint (certificate : Bool) : ℝ :=
  if certificate then 1 else 0

private def tinyEnclosureDecision : ConeEnclosureDecision Bool where
  Safe := fun _ => True
  safeDecidable := fun _ => inferInstance

private def tinyVertexDecision : ConeCertificateDecision Bool Bool where
  payload := id
  Valid := fun _ => True
  validDecidable := fun _ => inferInstance
  enclosureDecision := tinyEnclosureDecision

private def selectiveVertexDecision : ConeCertificateDecision Bool Bool where
  payload := id
  Valid := fun certificate => certificate = true
  validDecidable := fun _ => inferInstance
  enclosureDecision := tinyEnclosureDecision

private noncomputable def tinyEnclosureSpec :
    ConeEnclosureSpec ℝ Bool tinyEnclosureDecision where
  cone := ⊤
  Contains := fun certificate state => state = tinyPoint certificate
  safe_sound := fun _ _ => Set.mem_univ _

private noncomputable def tinyCertificateSpec :
    ConeCertificateSpec ℝ Bool Bool tinyVertexDecision where
  enclosure := tinyEnclosureSpec
  valid_safe := fun _ => trivial
  valid_nonempty := fun {certificate} _ =>
    ⟨tinyPoint certificate, rfl⟩

private noncomputable def tinyPointSpec :
    ConeCertificatePointSpec ℝ Bool Bool tinyVertexDecision where
  certificateSpec := tinyCertificateSpec
  point := tinyPoint
  point_contains := fun _ => rfl

private def emptyCertificate : FiniteHullCertificate Bool :=
  ⟨[]⟩

private def singletonCertificate : FiniteHullCertificate Bool :=
  ⟨[true]⟩

private def twoVertexCertificate : FiniteHullCertificate Bool :=
  ⟨[false, true]⟩

private def mixedValidityCertificate : FiniteHullCertificate Bool :=
  ⟨[true, false]⟩

example :
    FiniteHullCertificateChecker.check tinyVertexDecision emptyCertificate =
      false := by
  native_decide

example :
    FiniteHullCertificateChecker.check tinyVertexDecision singletonCertificate =
      true := by
  native_decide

example :
    FiniteHullCertificateChecker.check tinyVertexDecision twoVertexCertificate =
      true := by
  native_decide

example : tinyPoint false ≠ tinyPoint true := by
  norm_num [tinyPoint]

example :
    FiniteHullCertificateChecker.check selectiveVertexDecision
      mixedValidityCertificate = false := by
  native_decide

example :
    (convexHull ℝ (singletonCertificate.vertexSet tinyPointSpec)).Nonempty ∧
      convexHull ℝ (singletonCertificate.vertexSet tinyPointSpec) ⊆
        tinyPointSpec.certificateSpec.enclosure.cone := by
  apply FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone tinyPointSpec
  native_decide

example :
    (convexHull ℝ (twoVertexCertificate.vertexSet tinyPointSpec)).Nonempty ∧
      convexHull ℝ (twoVertexCertificate.vertexSet tinyPointSpec) ⊆
        tinyPointSpec.certificateSpec.enclosure.cone := by
  apply FiniteHullCertificateChecker.check_nonempty_and_all_mem_cone tinyPointSpec
  native_decide

end Examples

end LeanPolar
