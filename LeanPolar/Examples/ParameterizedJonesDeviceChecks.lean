module

public import LeanPolar.Jones.ParameterizedDevices

/-!
# Parameterized Jones-device regression checks

These named checks pin the general, real-parameter API for Paper B.  They use
LeanPolar's algebraic `S₃ = -2 im(C₀₁)` convention only; no laboratory
handedness is inferred.
-/

@[expose] public section

namespace LeanPolar

open scoped ComplexOrder

namespace ParameterizedJonesDeviceChecks

theorem active_passive_rotation_round_trip (theta : ℝ) :
    JonesMat.activeRotation theta * JonesMat.passiveBasisRotation theta = 1 :=
  JonesMat.activeRotation_mul_passiveBasisRotation theta

theorem first_J1_then_J2_is_J2_mul_J1
    (J1 J2 : JonesMat) (psi : JonesVec) :
    Matrix.mulVec (J2 * J1) psi =
      Matrix.mulVec J2 (Matrix.mulVec J1 psi) :=
  JonesMat.mulVec_first_then_second J1 J2 psi

theorem fast_axis_x_qwp_plus_exact :
    JonesMat.qwpPlus = !![(1 : ℂ), 0; 0, Complex.I] :=
  JonesMat.qwpPlus_eq_diagonal

theorem fast_axis_x_qwp_minus_exact :
    JonesMat.qwpMinus = !![(1 : ℂ), 0; 0, -Complex.I] :=
  JonesMat.qwpMinus_eq_diagonal

theorem arbitrary_linear_projector_is_psd (theta : ℝ) :
    (JonesMat.linearProjector theta).PosSemidef :=
  JonesMat.linearProjector_posSemidef theta

theorem arbitrary_linear_projector_is_hermitian (theta : ℝ) :
    (JonesMat.linearProjector theta).IsHermitian :=
  JonesMat.linearProjector_isHermitian theta

theorem arbitrary_linear_projector_is_idempotent (theta : ℝ) :
    JonesMat.linearProjector theta * JonesMat.linearProjector theta =
      JonesMat.linearProjector theta :=
  JonesMat.linearProjector_mul_self theta

theorem general_malus_law (theta phi : ℝ) :
    JonesVec.intensity
        (Matrix.mulVec (JonesMat.linearProjector theta)
          (JonesVec.linearAxis phi)) =
      Real.cos (phi - theta) ^ 2 :=
  JonesMat.malus_law theta phi

theorem right_chain_matches_right_circular_measurement (s : Stokes) :
    JonesMat.analyzerIntensity JonesMat.rightCircularAnalyzerChain s =
      JonesMat.analyzerIntensity JonesMat.rightCircularProjector s :=
  JonesMat.rightCircularAnalyzerChain_measurement_eq s

theorem left_chain_matches_left_circular_measurement (s : Stokes) :
    JonesMat.analyzerIntensity JonesMat.leftCircularAnalyzerChain s =
      JonesMat.analyzerIntensity JonesMat.leftCircularProjector s :=
  JonesMat.leftCircularAnalyzerChain_measurement_eq s

theorem circular_chain_pair_recovers_s3 (s : Stokes) :
    JonesMat.analyzerIntensity JonesMat.rightCircularAnalyzerChain s -
        JonesMat.analyzerIntensity JonesMat.leftCircularAnalyzerChain s = s.s3 :=
  JonesMat.circularAnalyzerChains_recover_s3 s

theorem retarder_analyzer_order_is_noncommutative :
    JonesMat.diagonalProjector * JonesMat.qwpMinus ≠
      JonesMat.qwpMinus * JonesMat.diagonalProjector :=
  JonesMat.diagonalProjector_qwpMinus_ne_qwpMinus_diagonalProjector

end ParameterizedJonesDeviceChecks

end LeanPolar
