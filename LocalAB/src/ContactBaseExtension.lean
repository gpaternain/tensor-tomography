import ContactBaseMotion
import PreparedTransport

/-! The extension supplied for the analytic argument already gives the
real differentiability required for the transport calculation. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory Boxes OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    {μ : Measure (Coord Z)} [μ.IsAddHaarMeasure] {ν : Measure Z} [ν.IsAddHaarMeasure]
    {F : Space Z → ℝ × Z → ℂ}

/-- Joint smoothness of the cone in an open neighbourhood of the mark. -/
theorem ExtensionCells.smooth_cone (h : ExtensionCells μ ν F) :
    ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      ContDiffAt ℝ ∞ (coneLift F) y := by
  obtain ⟨T,ρ,r,P,k,L,W,_,g,_⟩ := h 1 one_pos
  have ht := g.positive
  have hp : 0 < ρ := lt_trans (by positivity) g.margin
  let q := fun y : Space Z × Space Z => y.2.2.1⁻¹ • (y.2.1,y.2.2.2)
  let p := ((0 : Space Z),((0,1,0) : Space Z))
  have hq {y : Space Z × Space Z} (hy : y.2.2.1 ≠ 0) : ContDiffAt ℝ ∞ q y :=
    ((show ContDiffAt ℝ ∞ (fun y : Space Z × Space Z => y.2.2.1) y from
      contDiffAt_snd.snd.fst).inv hy).smul (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd)
  have hq0 : q p = 0 := by simp [p,q]
  have hq' : Tendsto q (𝓝 p) (𝓝 0) := hq0 ▸ (hq (y := p) one_ne_zero).continuousAt.tendsto
  have hy : ∀ᶠ y in 𝓝 p, y.2.2.1 ≠ 0 :=
    (continuousAt_snd (p := p)).snd.fst.tendsto.eventually_ne one_ne_zero
  have hc : ∀ᶠ y in 𝓝 p, y.1 ∈ ball (0 : Space Z) r ∧ q y ∈ ball 0 ρ :=
    ((continuousAt_fst (p := p)).tendsto.eventually (ball_mem_nhds _ g.patch)).and
      (hq'.eventually (ball_mem_nhds _ hp))
  filter_upwards [hy,hc,hc.eventually_nhds] with y hn hb he
  have hl : L (q y) ∈ ball 0 ρ := by
    have hz := hb.2
    rw [mem_ball,dist_zero_right] at hz ⊢
    exact (L.le_opNorm _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) g.norm).trans_lt hz)
  have hd := (g.smooth _ hb.1 _ hl).comp y
    (contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp y (hq hn)))
  have hs : ContDiffAt ℝ ∞ (fun z : Space Z × Space Z => z.2.2.1) y :=
    contDiffAt_snd.snd.fst
  apply (hs.smul hd).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  simp only [Function.comp_apply,g.agree _ hz.1 _ hz.2]
  norm_num [coneLift,Laurent.extend,q]

variable [FiniteDimensional ℝ E] {c : VelocityChart E V} {w : E × V → ℝ}
    {p : E × V} {s : E → ℝ} {C : ContactChart Z c.ev p s}

/-- Transport on the image of the sphere follows from the frame law
and the extension already needed for the contour construction. -/
theorem FrameTransport.extension_motion (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hc : ExtensionCells μ ν (C.difference w a)) :
    ∀ᶠ z in 𝓝 p,
      fderiv ℝ (coneLift (C.difference w a)) (T.forward C.χ z)
        ((T.forward C.χ z).2,T.acceleration C.χ z.1 (c.θ z.2).val (c.θ z.2).val) =
      ((diag (T.f z.1) (c.θ z.2).val - cov T.g a z.1 (c.θ z.2).val (c.θ z.2).val : ℝ) : ℂ) := by
  obtain ⟨b,hb,he⟩ := smooth_germ ha
  have hz : T.forward C.χ p = (0,(0,1,0)) := by
    have e : T.forward C.χ p = (C.χ p.1,(C.v p).2.1,(C.v p).1,(C.v p).2.2) := by
      rw [h.frame]
      rfl
    rw [e,h.center,h.axis]
    rfl
  have ht : Tendsto (T.forward C.χ) (𝓝 p) (𝓝 (0,(0,1,0))) := by
    rw [← hz]
    exact (T.forward_derivative (z := p) C.smooth.self_of_nhds
      hσ.self_of_nhds).1.continuousAt.tendsto
  have eq : coneLift (C.difference w a) =ᶠ[𝓝 (0,((0,1,0) : Space Z))]
      coneLift (C.difference w b) := by
    filter_upwards [continuousAt_fst.tendsto.eventually (C.back.eventually he)] with y hy
    simp only [coneLift,Laurent.extend,ContactChart.difference,hy]
  filter_upwards [T.cone_motion h b hb hσ,ht.eventually hc.smooth_cone,
    ht.eventually eq.eventuallyEq_nhds,(continuousAt_fst (p := p)).tendsto.eventually
      he.eventuallyEq_nhds] with z hz' hd h₁ h₂
  rw [h₁.fderiv_eq,cov,h₂.fderiv_eq,h₂.self_of_nhds]
  exact hz' ((hd.differentiableAt (by simp)).congr_of_eventuallyEq h₁.symm)

end
end OnePatch.Physical.Geometry.Contour
