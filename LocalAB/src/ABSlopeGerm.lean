import ABSlopePatch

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

/-- Pass from a mixed germ to one complex ball common to the nearby bases. -/
theorem Mixed.ball (h : Mixed u p) : ∃ r, AngularBall u p r := by
  obtain ⟨W,hw,he⟩ := h
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min a b,lt_min ha hb,W,?_⟩
  filter_upwards [ball_mem_nhds p.1 (lt_min ha hb)] with x hx
  constructor
  · intro w hw
    refine ha' (a := (x,w)) ?_
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ball_subset_ball (min_le_left a b) hx, ball_subset_ball (min_le_left a b) hw⟩
  · intro v hv
    refine hb' (a := (x,v)) ?_
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨ball_subset_ball (min_le_right a b) hx, ball_subset_ball (min_le_right a b) hv⟩

theorem AngularBall.mixed (h : AngularBall u p r) : Mixed u p := by
  obtain ⟨hr,W,hw⟩ := h
  refine ⟨W,?_,?_⟩
  · filter_upwards [continuousAt_fst.tendsto.eventually hw,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))]
      with z hz hz'
    exact hz.1 _ hz'
  · filter_upwards [continuousAt_fst.tendsto.eventually hw,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))]
      with z hz hz'
    exact hz.2 _ hz'

theorem Mixed.smooth (h : Mixed u p) : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z := by
  obtain ⟨W,hw,he⟩ := h
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i : Fin n =>
      Complex.ofRealCLM.comp (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)
  have hg : ContDiff ℝ ∞ (fun z : X × (Fin n → ℝ) => (z.1,realAngles z.2)) :=
    contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  filter_upwards [(hg.continuous.tendsto p).eventually hw, he.eventually_nhds] with z hz he'
  apply (Complex.reCLM.contDiff.contDiffAt.comp z (hz.1.comp z hg.contDiffAt)).congr_of_eventuallyEq
  filter_upwards [he'] with y hy
  change u y = (W (y.1,realAngles y.2)).re
  rw [hy,Complex.ofReal_re]

/-- In an analytic angular chart the smooth unit-sphere field has a
smooth homogeneous lift in a neighborhood of its marked vector. -/
theorem VelocityChart.radial_smooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : VelocityChart E (Fin n → ℝ)} {p : E × (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    (k : ℕ) (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z) :
    ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖^k * u (z.1,c.radial z.2)) z := by
  have ht : Tendsto (fun z : E × E => (z.1,c.radial z.2)) (𝓝 (p.1,(c.θ p.2).val)) (𝓝 p) :=
    continuousAt_fst.tendsto.prodMk_nhds ((c.tends_radial _).comp continuousAt_snd.tendsto)
  have hn : (c.θ p.2).val ≠ 0 := norm_ne_zero_iff.mp ((c.θ p.2).property.trans_ne one_ne_zero)
  filter_upwards [ht.eventually hw,
    continuousAt_snd.tendsto.eventually hc.eventually_analyticAt,
    continuousAt_snd.tendsto.eventually (eventually_ne_nhds hn)] with z hz hr hz'
  have hs : ContDiffAt ℝ ∞ (fun t : E × E => (t.1,c.radial t.2)) z :=
    contDiffAt_fst.prodMk (hr.contDiffAt.comp z contDiffAt_snd)
  exact ((contDiffAt_snd.norm ℝ hz').pow k).mul (hz.comp z hs)

end
end OnePatch.Physical.Geometry.Contour
