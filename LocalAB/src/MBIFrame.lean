import MBIObserved
import MSFrame
import Packets

/-! With orthonormal coordinates the unnormalised negative phase agrees
exactly with the packet synthesis integral, with no Jacobian factor. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeFrame (b : OrthonormalBasis (Fin p) ℝ E) (η : Fin p → ℝ) : E :=
  b.repr.symm ((WithLp.equiv 2 (Fin p → ℝ)).symm η)

theorem slopeFrame_cont (b : OrthonormalBasis (Fin p) ℝ E) : Continuous (slopeFrame b) :=
  b.repr.symm.continuous.comp (PiLp.continuous_equiv_symm _ _)

theorem slopeFrame_lower (b : OrthonormalBasis (Fin p) ℝ E) (η : Fin p → ℝ) :
    ‖η‖ ≤ ‖slopeFrame b η‖ := by
  rw [slopeFrame, LinearIsometryEquiv.norm_map]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => PiLp.norm_apply_le _ j)

theorem bandPhase_packet (b : OrthonormalBasis (Fin p) ℝ E) (η x : Fin p → ℝ) :
    Complex.exp (bandPhase η (realAngles x)) = Packets.phase (-slopeFrame b η) (slopeFrame b x) := by
  rw [bandPhase_real, Packets.phase, inner_neg_left, slopeFrame, slopeFrame,
    b.repr.symm.inner_map_map, PiLp.inner_apply]
  simp [RCLike.inner_apply', mul_comm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem bandIntegral_packet (b : OrthonormalBasis (Fin p) ℝ E) (F : E → ℂ) (x : Fin p → ℝ) :
    (∫ η, Complex.exp (bandPhase η (realAngles x)) * F (slopeFrame b η)) =
      Packets.synthesis F (slopeFrame b x) := by
  have hp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin p)).symm volume volume :=
    PiLp.volume_preserving_equiv_symm (Fin p)
  unfold Packets.synthesis
  rw [← b.measurePreserving_repr_symm.integral_comp b.repr.symm.toHomeomorph.measurableEmbedding,
    ← hp.integral_comp']
  apply integral_congr_ae
  refine Eventually.of_forall fun η => ?_
  exact congrArg (fun c => c * F (slopeFrame b η)) (bandPhase_packet b η x)

variable [SecondCountableTopology E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

theorem bandIntegral_baseSlice_packet_ae (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (x : Fin p → ℝ) :
    (fun y => bandIntegral (fun η => baseSlice v (slopeFrame b η)) (realAngles x) y) =ᵐ[volume]
      (fun y : ℝ × E => Packets.synthesis (fun ξ => rep v (y.1,y.2,ξ)) (slopeFrame b x)) := by
  refine (bandIntegral_baseSlice_ae v (slopeFrame b) (slopeFrame_cont b)
    (slopeFrame_lower b) x).trans (Eventually.of_forall fun y => ?_)
  exact bandIntegral_packet b (fun ξ => rep v (y.1,y.2,ξ)) x

theorem observed_of_packet (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H) (x : Fin p → ℝ)
    (U : Lp ℂ 2 (volume : Measure (ℝ × E)))
    (hU : U =ᵐ[volume] (fun y : ℝ × E =>
      Packets.synthesis (fun ξ => rep v (y.1,y.2,ξ)) (slopeFrame b x))) :
    observed (slopeFrame b) L v x = L U := by
  apply observed_of_representative v _ (slopeFrame_cont b) (slopeFrame_lower b)
  exact hU.trans (Eventually.of_forall fun y =>
    (bandIntegral_packet b (fun ξ => rep v (y.1,y.2,ξ)) x).symm)

end
end OnePatch.Midpoint
