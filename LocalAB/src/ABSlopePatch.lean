import ABSlope

/-! Passing between the mixed germ and the two local extension formats. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric OnePatch.Boundary OnePatch.RankTwo
open OnePatch.Midpoint
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

variable {u : X × (Fin n → ℝ) → ℝ} {p : X × (Fin n → ℝ)} {r : ℝ}

theorem Mixed.analyticAt (h : Mixed u p) :
    AnalyticAt ℝ (fun v => u (p.1,v)) p.2 := by
  let v : X × (Fin n → ℝ) → ℝ := fun z => u (p + z)
  have hm : Mixed v 0 := by
    obtain ⟨W,hw,he⟩ := h
    let c := (p.1,realAngles p.2)
    have h0 : realAngles (0 : Fin n → ℝ) = 0 := by ext; simp [realAngles]
    refine ⟨fun z => W (c + z),?_,?_⟩
    · change ∀ᶠ z in 𝓝 ((0 : X),realAngles (0 : Fin n → ℝ)), _
      rw [h0]
      have ht : Tendsto (fun z => c + z) (𝓝 0) (𝓝 c) := by
        simpa using (continuous_const.add continuous_id : Continuous (fun z => c + z)).tendsto 0
      filter_upwards [ht.eventually hw] with z hz
      exact ⟨hz.1.comp z (contDiffAt_const.add contDiffAt_id),
        hz.2.comp (f := fun w => c.2 + w) z.2 ((differentiableAt_const _).add differentiableAt_id)⟩
    · have ht : Tendsto (fun z => p + z) (𝓝 0) (𝓝 p) := by
        simpa using (continuous_const.add continuous_id : Continuous (fun z => p + z)).tendsto 0
      filter_upwards [ht.eventually he] with z hz
      have heq : c + (z.1,realAngles z.2) = ((p+z).1,realAngles (p+z).2) := by
        ext <;> simp [c,realAngles]
      rw [heq,hz]
  obtain ⟨d,Q,hd,hq⟩ := common_series hm.toJoint
  have hg := (hq 0 (mem_ball_self hd)).analyticAt
  have hg' : AnalyticAt ℝ (fun w => (v (0,w) : ℂ)) (p.2 - p.2) := by
    rw [sub_self]
    exact hg
  have ha := (Complex.reCLM.analyticAt _).comp (hg'.comp (f := fun w => w - p.2)
    (analyticAt_id.fun_sub analyticAt_const))
  apply ha.congr
  filter_upwards with x
  have he : p + (0, x - p.2) = (p.1,x) := by ext <;> simp
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re, v, he]

private theorem realAngles_ball {v w : Fin n → ℝ} (hr : 0 < r)
    (hv : v ∈ ball w r) : realAngles v ∈ ball (realAngles w) r := by
  simp only [mem_ball, dist_eq_norm, pi_norm_lt_iff hr, realAngles,Pi.sub_apply,
    ← Complex.ofReal_sub,Complex.norm_real] at hv ⊢
  exact hv

/-- Pointwise holomorphy throughout the angular ball gives real
analyticity throughout its real trace, without reducing its radius. -/
theorem AngularBall.analytic (h : AngularBall u p r) :
    ∀ᶠ x in 𝓝 p.1, AnalyticOnNhd ℝ (fun v => u (x,v)) (ball p.2 r) := by
  obtain ⟨hr,W,hw⟩ := h
  filter_upwards [hw.eventually_nhds] with x hx
  intro v hv
  apply Mixed.analyticAt (p := (x,v)) (u := u)
  refine ⟨W,?_,?_⟩
  · filter_upwards [continuousAt_fst.tendsto.eventually hx,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem (realAngles_ball hr hv))]
      with z hz hz'
    exact hz.1 _ hz'
  · filter_upwards [continuousAt_fst.tendsto.eventually hx,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem hv)] with z hz hz'
    exact hz.2 _ hz'

theorem AngularBall.smooth (h : AngularBall u p r) :
    ∀ v ∈ ball p.2 r, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => u (y,v)) x := by
  obtain ⟨hr,W,hw⟩ := h
  intro v hv
  filter_upwards [hw.eventually_nhds] with x hx
  have hs := (hx.self_of_nhds.1 _ (realAngles_ball hr hv)).1
  have hh := hs.comp (f := fun y => (y,realAngles v)) x (contDiffAt_id.prodMk contDiffAt_const)
  apply (Complex.reCLM.contDiff.contDiffAt.comp x hh).congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  change u (y,v) = (W (y,realAngles v)).re
  rw [hy.2 _ hv,Complex.ofReal_re]

end
end OnePatch.Physical.Geometry.Contour
