module

public import LeanPolar.Maxwell.HarmonicWaveXMaxwellWitness
public import LeanPolar.Maxwell.BianisotropicPlaneWaveFull
public import LeanPolar.Maxwell.SpatialDeviceRealization
public import LeanPolar.Maxwell.SpatialManufacturedSources
public import LeanPolar.Maxwell.SpatialPolarizationField
public import LeanPolar.Maxwell.PhyslibComplexCalculus
public import LeanPolar.Maxwell.PhyslibSmoothMaxwell
public import LeanPolar.Maxwell.PhyslibHarmonicSpatialBridge
public import LeanPolar.Jones.PassivityEquivalence
public import LeanPolar.Mueller.OperationalPhysicalityExtensions
public import LeanPolar.Mueller.MixedTraceGain
public import LeanPolar.Mueller.ChoiBridge
public import LeanPolar.Mueller.WeightedContraction
public import LeanPolar.Mueller.DeterministicTrace
public import LeanPolar.Mueller.TracePSD
public import LeanPolar.Instrument.ParameterizedSixAnalyzer
public import LeanPolar.Mueller.KrausChannel
public import LeanPolar.Mueller.CovarianceJonesWitness
public import LeanPolar.Mueller.KrausPassivity
public import LeanPolar.Mueller.ContractiveKrausPhysicality
public import LeanPolar.Mueller.ReciprocalPhysicality
public import LeanPolar.Mueller.PhysicalityLayers

/-!
# Public entry point for the unified polarization theory increment

This small import surface collects the concrete Maxwell/Physlib witness and
the representation-bound operational Mueller API.  The large historical root
module remains unchanged so the increment can be built and reviewed
independently before promotion.
-/
