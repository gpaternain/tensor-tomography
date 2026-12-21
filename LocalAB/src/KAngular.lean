import JAngular
import KChart

/-! A single normalized extension recovers the common angular ball in
the original velocity coordinates. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory OnePatch.Boundary OnePatch.RankTwo
open OnePatch.Midpoint
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 200000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}


theorem ContactChart.Adapted.tensor_angular {j : ℕ} {σ : E → E →L[ℝ] E}
    (h : ContactChart.Adapted c p s σ C) (he : SingleExtension (C.weighted j w)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in 𝓝 p.1,
      AnalyticOnNhd ℝ (fun v => w (x,v)) (ball p.2 b) := by
  obtain ⟨T,ρ,r,P,k,L,W,g⟩ := he
  have hpos := g.positive
  have hρ : 0 < ρ := lt_trans (by positivity) g.margin
  let d : E × V → ℝ := fun z => (C.v z).1
  let q : E × V → ℝ × Z := fun z => (d z)⁻¹ • (C.v z).2
  have hh : ∀ᶠ z in 𝓝 p, C.χ z.1 ∈ ball 0 r ∧ q z ∈ ball 0 ρ ∧ d z ≠ 0 ∧
      d z ^ j * (C.weighted j w (C.χ z.1) (q z)).re = w z := by
    have hm := C.direction (prod_mem_nhds (ball_mem_nhds _ g.patch) (ball_mem_nhds _ hρ))
    filter_upwards [hm,C.inverse,C.weighted_inverse j w] with z hz hz' hzw
    refine ⟨hz.1,hz.2,left_ne_zero_of_mul_eq_one hz'.2.2,?_⟩
    rw [← Complex.ofReal_pow] at hzw
    simpa only [d,q,Complex.re_ofReal_mul,Complex.ofReal_re] using congrArg Complex.re hzw
  obtain ⟨U,hU,V',hV',hUV⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hV'
  refine ⟨b,hb,?_⟩
  filter_upwards [hU] with x hx
  intro v hv
  obtain ⟨h₁,h₂,h₃,_⟩ := hUV (show (x,v) ∈ U ×ˢ V' from ⟨hx,hb' hv⟩)
  have ha : AnalyticAt ℝ (fun y => C.v (x,y)) v := by
    simp only [h.frame]
    exact ((ContactChart.frameMap C.χ σ x).analyticAt _).comp (c.analytic v (mem_univ _))
  have hd : AnalyticAt ℝ (fun y => d (x,y)) v :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Z)).analyticAt _).comp ha
  have ht : AnalyticAt ℝ (fun y => (C.v (x,y)).2) v :=
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)).analyticAt _).comp ha
  have hq : AnalyticAt ℝ (fun y => q (x,y)) v := (hd.inv h₃).fun_smul ht
  have hf := (g.series _ h₁).analyticAt_of_mem (y := q (x,v)) (by
    rw [EMetric.mem_ball,edist_lt_ofReal]
    exact h₂)
  have hfq := hf.comp (f := fun y => q (x,y)) hq
  have hrq : AnalyticAt ℝ (fun y => (C.weighted j w (C.χ x) (q (x,y))).re) v :=
    (Complex.reCLM.analyticAt _).comp (f := fun y => C.weighted j w (C.χ x) (q (x,y))) hfq
  apply ((hd.fun_pow j).fun_mul hrq).congr
  filter_upwards [isOpen_ball.mem_nhds hv] with y hy
  exact (hUV (show (x,y) ∈ U ×ˢ V' from ⟨hx,hb' hy⟩)).2.2.2

end
end OnePatch.Physical.Geometry.Contour
