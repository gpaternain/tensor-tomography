import PMJoint
import RDrift
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the joint synthesis in time. The differentiated test
vector supplies a Schwartz bound independent of time. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

private theorem flow_majorant (v : Test E) :
    ∃ B : E × E → ℝ, Integrable B ∧ ∀ t k, ‖rep v (t,k)‖ ≤ B k := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (E × E)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let F := rep v
  let n := (volume : Measure (E × E)).integrablePower
  let C := (SchwartzMap.seminorm ℝ 0 0) F
  let D := (SchwartzMap.seminorm ℝ (0+n) 0) F
  have hg := (SchwartzMap.integrable_pow_neg_integrablePower (volume : Measure (E × E))).const_mul
    (2^n * (C+D))
  refine ⟨_,hg,fun t k => ?_⟩
  have hz : ‖k‖ ≤ ‖(t,k)‖ := norm_snd_le (t,k)
  simpa only [pow_zero,one_mul] using
    SchwartzMap.pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := n)
      (norm_nonneg k) (norm_nonneg (F (t,k))) (F.norm_le_seminorm ℝ _)
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz (0+n))
        (norm_nonneg _)).trans (F.norm_pow_mul_le_seminorm ℝ _ _))

private theorem raw_deriv (v : Test E) (t : ℝ) (x q : E) :
    HasDerivAt (fun h : ℝ => rawPhysical (rep v) (t+h) (x,q))
      (rawPhysical (rep (applyOp (diffOp (1,0,0)) v)) t (x,q)) 0 := by
  let u := applyOp (diffOp (1,0,0)) v
  let M := fun k : E × E => phase (-k.1) x * phase (-k.2) q
  let F := fun (z : Test E) (h : ℝ) (k : E × E) => M k * rep z (t+h,k)
  have hm (z : Test E) (h : ℝ) : AEStronglyMeasurable (F z h) volume := by
    have hm' : Continuous M := by unfold M phase; fun_prop
    exact (hm'.mul ((rep z).continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have he (z : Test E) (h : ℝ) (k : E × E) : ‖F z h k‖ = ‖rep z (t+h,k)‖ := by
    simp only [F,M,norm_mul,phase_norm,one_mul]
  have hi : Integrable (F v 0) := by
    obtain ⟨B,hB,hbound⟩ := flow_majorant v
    refine hB.mono' (hm v 0) (Eventually.of_forall fun k => ?_)
    rw [he]
    exact hbound _ _
  obtain ⟨B,hB,hbound⟩ := flow_majorant u
  have hd (k : E × E) (h : ℝ) : HasDerivAt (fun r => F v r k) (F u h k) h := by
    have hh : HasDerivAt (fun r => ((t+r,k) : Phase E)) (1,0,0) h :=
      ((hasDerivAt_id' h).const_add t).prodMk (hasDerivAt_const h k)
    unfold F u
    rw [rep_diffOp]
    exact ((rep v).differentiableAt.hasFDerivAt.comp_hasDerivAt h hh).const_mul _
  have hr := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F v)
    (F' := F u) (x₀ := (0:ℝ)) zero_lt_one (Eventually.of_forall (hm v)) hi (hm u 0)
    (Eventually.of_forall fun k h _ => (he u h k).trans_le (hbound _ _))
    hB (Eventually.of_forall fun k h _ => hd k h)).2
  simp only [raw_joint,jointSynthesis]
  simpa only [F,M,add_zero] using hr

theorem physical_time (v : Test E) (t : ℝ) (x q : E) :
    HasDerivAt (fun h : ℝ => physical v (t+h,x) q)
      (physical (applyOp (diffOp (1,0,0)) v) (t,x) q) 0 := by
  simp only [physical_raw]
  exact (raw_deriv v t x q).const_mul _

end
end OnePatch.Angular.Calculus.Realization
