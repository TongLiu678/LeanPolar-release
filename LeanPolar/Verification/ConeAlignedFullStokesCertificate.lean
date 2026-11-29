module

public import LeanPolar.Reconstruction.ConeAlignedFullStokes
public import LeanPolar.Verification.FullStokesRobustCertificate
public import LeanPolar.Verification.StokesConeEnclosure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exact-rational cone-aligned full-Stokes certificates

The certificate embeds the existing uncertain six-state forward model but does
not require its raw inverse box to be physical.  Instead, it checks a uniform
contraction of `S1`, `S2`, and `S3`, recomputes the contracted output box, and
requires that whole box to lie in the Stokes cone.  Accuracy claims include the
resulting depolarization bias.
-/

@[expose] public section

namespace LeanPolar

namespace Verification

/-- SHA-256 of the cone-aligned measurement/reconstruction source manifest. -/
def expectedConeAlignedFullStokesSourceHash : String :=
  "60d422a4d4122b176325c9ceb3614fca42c8925cc82863d1555de476b7144ea3"

/-- SHA-256 of `tests/fixtures/cone_aligned_full_stokes_cases.json`. -/
def expectedConeAlignedFullStokesModelHash : String :=
  "c1e441084291e309d832aae21a3488a564d393b730052af7a45a4b99462a2add"

/-- First-version non-vacuity policy: retain at least 99% of every polarized
coordinate.  This is a checker policy, not a universal physical constant. -/
def minimumPolarizationRetention : ℚ := 99 / 100

/-- Proof-carrying object for a cone-aligned postprocessed six-state inverse. -/
structure ConeAlignedFullStokesCertificate where
  sourceHash : String
  modelHash : String
  raw : FullStokesRobustReconstructionCertificate
  polarizationScale : ℚ
  output : Fin 4 → RationalInterval
  physicalityMarginLower : ℚ
  reconstructionLInfUpper : ℚ
  reconstructionL1Upper : ℚ
  arithmeticSemantics : ArithmeticSemantics
  producerVersion : String

namespace ConeAlignedFullStokesCertificate

/-- Exact output box obtained by applying the nonnegative contraction to the
raw inverse box centered at truth. -/
def expectedOutput (certificate : ConeAlignedFullStokesCertificate)
    (coordinate : Fin 4) : RationalInterval :=
  ![.centered certificate.raw.truth.s0 certificate.raw.coordinateError,
    .centered (certificate.polarizationScale * certificate.raw.truth.s1)
      (certificate.polarizationScale * certificate.raw.coordinateError),
    .centered (certificate.polarizationScale * certificate.raw.truth.s2)
      (certificate.polarizationScale * certificate.raw.coordinateError),
    .centered (certificate.polarizationScale * certificate.raw.truth.s3)
      (certificate.polarizationScale * certificate.raw.coordinateError)] coordinate

/-- Componentwise error after contraction, measured against the uncontracted
truth.  Polarized coordinates include both propagated raw error and explicit
contraction bias. -/
def coordinateError (certificate : ConeAlignedFullStokesCertificate)
    (coordinate : Fin 4) : ℚ :=
  ![certificate.raw.coordinateError,
    (1 - certificate.polarizationScale) * |certificate.raw.truth.s1| +
      certificate.polarizationScale * certificate.raw.coordinateError,
    (1 - certificate.polarizationScale) * |certificate.raw.truth.s2| +
      certificate.polarizationScale * certificate.raw.coordinateError,
    (1 - certificate.polarizationScale) * |certificate.raw.truth.s3| +
      certificate.polarizationScale * certificate.raw.coordinateError] coordinate

def expectedLInfError (certificate : ConeAlignedFullStokesCertificate) : ℚ :=
  max (max (certificate.coordinateError 0) (certificate.coordinateError 1))
    (max (certificate.coordinateError 2) (certificate.coordinateError 3))

def expectedL1Error (certificate : ConeAlignedFullStokesCertificate) : ℚ :=
  certificate.coordinateError 0 + certificate.coordinateError 1 +
    certificate.coordinateError 2 + certificate.coordinateError 3

def outputPhysicalityMargin
    (certificate : ConeAlignedFullStokesCertificate) : ℚ :=
  stokesBoxMargin certificate.output

def MetadataValid (certificate : ConeAlignedFullStokesCertificate) : Prop :=
  certificate.sourceHash = expectedConeAlignedFullStokesSourceHash ∧
    certificate.modelHash = expectedConeAlignedFullStokesModelHash ∧
    certificate.arithmeticSemantics = .exactRational ∧
    certificate.producerVersion ≠ ""

def BoxesOrdered (certificate : ConeAlignedFullStokesCertificate) : Prop :=
  ∀ coordinate, (certificate.output coordinate).Ordered

/-- Link the untrusted producer's scale and output to the checked contraction.
The retention floor prevents the trivial all-unpolarized output from passing. -/
def ModelMatches (certificate : ConeAlignedFullStokesCertificate) : Prop :=
  minimumPolarizationRetention ≤ certificate.polarizationScale ∧
    certificate.polarizationScale ≤ 1 ∧
    ∀ coordinate,
      certificate.output coordinate = certificate.expectedOutput coordinate

def ClaimsSound (certificate : ConeAlignedFullStokesCertificate) : Prop :=
  0 ≤ (certificate.output 0).lower ∧
    0 ≤ certificate.physicalityMarginLower ∧
    certificate.physicalityMarginLower ≤ certificate.outputPhysicalityMargin ∧
    0 ≤ certificate.reconstructionLInfUpper ∧
    certificate.expectedLInfError ≤ certificate.reconstructionLInfUpper ∧
    0 ≤ certificate.reconstructionL1Upper ∧
    certificate.expectedL1Error ≤ certificate.reconstructionL1Upper

def Valid (certificate : ConeAlignedFullStokesCertificate) : Prop :=
  certificate.MetadataValid ∧ certificate.raw.ForwardValid ∧
    certificate.BoxesOrdered ∧ certificate.ModelMatches ∧ certificate.ClaimsSound

instance (certificate : ConeAlignedFullStokesCertificate) :
    Decidable certificate.Valid := by
  unfold Valid MetadataValid BoxesOrdered ModelMatches ClaimsSound
  infer_instance

theorem Valid.scale_nonnegative {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid) : 0 ≤ certificate.polarizationScale := by
  have hMinimum : 0 ≤ minimumPolarizationRetention := by
    norm_num [minimumPolarizationRetention]
  exact hMinimum.trans valid.2.2.2.1.1

theorem Valid.scale_upper {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid) : certificate.polarizationScale ≤ 1 :=
  valid.2.2.2.1.2.1

/-- A valid complete certificate supplies the ordered, nonempty, safe payload
required by the shared cone-certificate interface. -/
theorem Valid.outputBoxSafe
    {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid) : StokesBoxSafe certificate.output := by
  rcases valid.2.2.2.2 with
    ⟨hIntensityLower, hClaimedMargin, hMarginBound, _, _, _, _⟩
  exact ⟨valid.2.2.1, hIntensityLower, hClaimedMargin.trans hMarginBound⟩

theorem Valid.outputBoxNonempty
    {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid) :
    ∃ state, RealStokesInBox state certificate.output :=
  stokesBoxSafe_nonempty valid.outputBoxSafe

/-- Every exact-real Stokes vector in an accepted contracted output box is
physical. -/
theorem Valid.outputBoxPhysicalReal
    {certificate : ConeAlignedFullStokesCertificate}
    (valid : certificate.Valid) {estimate : Stokes}
    (hEstimate : RealStokesInBox estimate certificate.output) :
    estimate.Physical := by
  have hCone : estimate ∈ stokesPhysicalCone :=
    stokesBoxEnclosure.safe_sound valid.outputBoxSafe hEstimate
  exact mem_stokesPhysicalCone.mp hCone

end ConeAlignedFullStokesCertificate

end Verification

end LeanPolar
