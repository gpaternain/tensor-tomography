import SStrictResult
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace OnePatch.RankTwo
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter Metric Topology
open scoped RealInnerProductSpace ContDiff NNReal
noncomputable section

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem ball_lipschitz {F : E → E} (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x ∈ sphere (0:E) 1, F x = 0) :
    ∃ C : ℝ, ∀ x y, ‖(ball (0:E) 1).indicator F x - (ball (0:E) 1).indicator F y‖ ≤
      C * ‖x-y‖ := by
  obtain ⟨c,hc⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  let C := max c 0
  have cp : 0 ≤ C := le_max_right _ _
  have h (x y : E) (hx : x ∈ closedBall (0:E) 1) (hy : y ∈ closedBall (0:E) 1) :
      ‖F x - F y‖ ≤ C * ‖x-y‖ :=
    (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun x _ => hf.differentiable (by simp) x)
      (fun x hx => (hc x hx).trans (le_max_left _ _)) hy hx
  have crossing (x y : E) (hx : x ∈ ball (0:E) 1) (hy : y ∉ ball (0:E) 1) :
      ‖F x‖ ≤ C * ‖x-y‖ := by
    have hx' : x ∈ closedBall x (dist y x) := mem_closedBall_self dist_nonneg
    have hy' : y ∈ closedBall x (dist y x) := mem_closedBall.mpr le_rfl
    obtain ⟨z,hz,hz'⟩ := (convex_closedBall x (dist y x)).isPreconnected.intermediate_value
      hx' hy' continuous_norm.continuousOn (show (1:ℝ) ∈ Icc ‖x‖ ‖y‖ from
        ⟨(mem_ball_zero_iff.mp hx).le,not_lt.mp (mt mem_ball_zero_iff.mpr hy)⟩)
    have h' := h x z (ball_subset_closedBall hx) (mem_closedBall_zero_iff.mpr hz'.le)
    rw [hb z (mem_sphere_zero_iff_norm.mpr hz'),sub_zero] at h'
    apply h'.trans
    apply mul_le_mul_of_nonneg_left _ cp
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm x z,dist_comm x y]
    exact mem_closedBall.mp hz
  refine ⟨C,fun x y => ?_⟩
  by_cases hx : x ∈ ball (0:E) 1
  · rw [indicator_of_mem hx]
    by_cases hy : y ∈ ball (0:E) 1
    · rw [indicator_of_mem hy]
      exact h x y (ball_subset_closedBall hx) (ball_subset_closedBall hy)
    rw [indicator_of_not_mem hy,sub_zero]
    exact crossing x y hx hy
  rw [indicator_of_not_mem hx]
  by_cases hy : y ∈ ball (0:E) 1
  · rw [indicator_of_mem hy,zero_sub,norm_neg,norm_sub_rev x y]
    exact crossing y x hy hx
  rw [indicator_of_not_mem hy,sub_zero,norm_zero]
  exact mul_nonneg cp (norm_nonneg _)

/-- A boundary-zero field on the unit ball has zero mean derivative. Extend
by zero, translate, and differentiate the constant integral. The sphere is
null and the translated difference quotients have a common integrable bound. -/
theorem ball_integral_fderiv {F : E → E} (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x ∈ sphere (0:E) 1, F x = 0) :
    (∫ x in ball (0:E) 1, fderiv ℝ F x ∂μ) = 0 := by
  let B := ball (0:E) 1
  let G := B.indicator F
  let D := B.indicator (fderiv ℝ F)
  have mB : MeasurableSet B := measurableSet_ball
  obtain ⟨C,hC⟩ := ball_lipschitz hf hb
  let b := (closedBall (0:E) 2).indicator (fun _ => C)
  have hb' : Integrable b μ :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const.mpr (Or.inr (isCompact_closedBall _ _).measure_lt_top))
  have hG : Integrable G μ := (integrable_indicator_iff mB).mpr
    ((hf.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall)
  have hD : AEStronglyMeasurable D μ :=
    ((hf.continuous_fderiv (by simp)).measurable.indicator mB).aestronglyMeasurable
  have hd : ∀ᵐ x ∂μ, HasFDerivAt (fun u => G (x + u)) (D x) 0 := by
    have hs : ∀ᵐ x ∂μ, x ∉ sphere (0:E) 1 := by
      rw [ae_iff]
      simpa only [not_not,setOf_mem_eq] using Measure.addHaar_sphere_of_ne_zero μ (0:E) one_ne_zero
    filter_upwards [hs] with x hx
    have ht : Tendsto (fun u => x + u) (𝓝 0) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun u : E => x + u)).tendsto 0
    rcases lt_or_gt_of_ne (mt mem_sphere_zero_iff_norm.mpr hx) with hi | hi
    · have hi' : x ∈ B := mem_ball_zero_iff.mpr hi
      change HasFDerivAt _ (B.indicator (fderiv ℝ F) x) _
      rw [indicator_of_mem hi']
      have h0 : HasFDerivAt F (fderiv ℝ F x) (x + (0:E)) := by
        rw [add_zero]
        exact (hf.differentiable (by simp) x).hasFDerivAt
      have h : HasFDerivAt (fun u => F (x+u)) (fderiv ℝ F x) 0 :=
        h0.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).const_add x)
      apply h.congr_of_eventuallyEq
      filter_upwards [ht.eventually (isOpen_ball.eventually_mem hi')] with u hu
      exact indicator_of_mem hu F
    · have ho : x ∉ B := mt mem_ball_zero_iff.mp (not_lt.mpr hi.le)
      change HasFDerivAt _ (B.indicator (fderiv ℝ F) x) _
      rw [indicator_of_not_mem ho]
      apply (hasFDerivAt_const (𝕜 := ℝ) (0:E) (0:E)).congr_of_eventuallyEq
      filter_upwards [ht.eventually (continuous_norm.continuousAt.eventually (lt_mem_nhds hi))]
        with u hu
      exact indicator_of_not_mem (mt mem_ball_zero_iff.mp (not_lt.mpr hu.le)) F
  have hl : ∀ᵐ x ∂μ, ∀ u ∈ ball (0:E) 1, ‖G (x+u) - G (x+0)‖ ≤ b x * ‖u-0‖ := by
    apply Eventually.of_forall
    intro x u hu
    rw [add_zero,sub_zero]
    unfold b
    by_cases hx : x ∈ closedBall (0:E) 2
    · rw [indicator_of_mem hx]
      simpa [G,B] using hC (x+u) x
    · rw [indicator_of_not_mem hx,zero_mul]
      have hx' : 2 < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
      have hx₁ : x ∉ B := mt mem_ball_zero_iff.mp (by linarith)
      have hx₂ : x+u ∉ B := by
        intro hxu
        have h := norm_sub_le (x+u) u
        rw [add_sub_cancel_right] at h
        linarith [mem_ball_zero_iff.mp hxu,mem_ball_zero_iff.mp hu]
      simp [G,indicator_of_not_mem hx₁,indicator_of_not_mem hx₂]
  have h := (hasFDerivAt_integral_of_dominated_loc_of_lip' (μ := μ)
    (F := fun u x => G (x+u)) (F' := D) (bound := b) (x₀ := 0)
    one_pos (fun u _ => ((hf.continuous.measurable.indicator mB).comp
      (measurable_id.add measurable_const)).aestronglyMeasurable)
    (by simpa using hG) hD hl hb' hd).2
  have hz := h.unique ((hasFDerivAt_const (∫ x, G x ∂μ) (0:E)).congr_of_eventuallyEq
    (Eventually.of_forall fun u => integral_add_right_eq_self G u))
  exact (integral_indicator (μ := μ) (f := fderiv ℝ F) mB).symm.trans hz

theorem ball_flux (e : OrthonormalBasis ι ℝ E) {F : E → E} (hf : ContDiff ℝ ∞ F)
    (hb : ∀ x ∈ sphere (0:E) 1, F x = 0) :
    (∫ x in ball (0:E) 1, ∑ i, ⟪e i, fderiv ℝ F x (e i)⟫ ∂μ) = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi : Integrable (fderiv ℝ F) (μ.restrict (ball (0:E) 1)) :=
    (((hf.continuous_fderiv (by simp)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall)
  rw [integral_finset_sum _ (fun i _ => (hi.apply_continuousLinearMap (e i)).const_inner (e i))]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_inner (hi.apply_continuousLinearMap (e i)),
    ← ContinuousLinearMap.integral_apply hi,ball_integral_fderiv μ hf hb]
  simp

end
end OnePatch.RankTwo
