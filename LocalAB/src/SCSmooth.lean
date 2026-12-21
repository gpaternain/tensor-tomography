import ConeMarked

/-! Smoothness on the real slope chart from the homogeneous physical primitive. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

variable [FiniteDimensional ℝ E]

theorem FrameTransport.projective_smooth (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖ * w (z.1,c.radial z.2)) z) :
    ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry (C.difference w 0)) z := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L := ContactChart.frameMap C.χ T.g.σ
  let φ := ContactChart.liftSlope L C.base
  have hL : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ L x := by
    filter_upwards [C.smooth,hσ] with x hx hy
    exact (contDiffAt_const (c := (ContactChart.reorder Z : Space Z →L[ℝ] Velocity Z))).clm_comp
      ((hx.fderiv_right (m := ∞) (by simp)).clm_comp hy)
  have hiL : (L p.1).IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv.comp (T.matrix_invertible h)
  obtain ⟨ht,hlin⟩ := ContactChart.inverse_near hL.self_of_nhds.continuousAt hiL
  have hbase := T.inverse_smooth h hi
  have hv : Tendsto φ (𝓝 0) (𝓝 (c.θ p.2).val) := by
    have e : (L p.1).inverse (1,0) = (c.θ p.2).val :=
      hiL.inverse_apply_eq.mpr (h.axis.symm.trans (h.frame p))
    rw [← e]
    exact ContactChart.eval_tendsto (ht.tendsto.comp (C.back.comp continuousAt_fst.tendsto))
      (tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto)
  have hb : Tendsto (fun z : Space Z × (ℝ × Z) => C.base z.1) (𝓝 0) (𝓝 p.1) :=
    C.back.comp continuousAt_fst.tendsto
  have he : uncurry (C.difference w 0) = Complex.ofRealCLM ∘
      (fun z : E × E => ‖z.2‖ * w (z.1,c.radial z.2)) ∘
        (fun z : Space Z × (ℝ × Z) => (C.base z.1,φ z)) := by
    funext z
    simp [uncurry, ContactChart.difference,h.factor,h.slope,φ,L]
  rw [he]
  filter_upwards [(hb.prodMk_nhds hv).eventually hw, hb.eventually hL, hb.eventually hlin,
    (continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually hbase]
      with z hz hl hin hβ
  change (L (C.base z.1)).IsInvertible at hin
  change ContDiffAt ℝ ∞ L (C.base z.1) at hl
  have hm₁ : ContDiffAt ℝ ∞ (fun x => (L x).inverse) (C.base z.1) :=
    (hin.contDiffAt_map_inverse (n := ∞)).comp _ hl
  have hm : ContDiffAt ℝ ∞ (fun y : Space Z × (ℝ × Z) => (L (C.base y.1)).inverse) z :=
    (hm₁.comp (f := C.base) z.1 hβ).comp z contDiffAt_fst
  have hv' : ContDiffAt ℝ ∞ φ z :=
    hm.clm_apply ((contDiffAt_const (c := (1:ℝ))).prodMk contDiffAt_snd)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (hz.comp z ((hβ.comp z contDiffAt_fst).prodMk hv'))

theorem real_cone_smooth {F : Space Z → ℝ × Z → ℂ}
    (hF : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z) :
    ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      ContDiffAt ℝ ∞ (coneLift F) y := by
  let q := fun y : Space Z × Space Z => y.2.2.1⁻¹ • (y.2.1,y.2.2.2)
  let p := ((0 : Space Z),((0,1,0) : Space Z))
  have hq {y : Space Z × Space Z} (hy : y.2.2.1 ≠ 0) : ContDiffAt ℝ ∞ q y :=
    ((show ContDiffAt ℝ ∞ (fun y : Space Z × Space Z => y.2.2.1) y from
      contDiffAt_snd.snd.fst).inv hy).smul (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd)
  have hq0 : q p = 0 := by simp [p,q]
  have hq' : Tendsto q (𝓝 p) (𝓝 0) := hq0 ▸ (hq (y := p) one_ne_zero).continuousAt.tendsto
  have hy : ∀ᶠ y in 𝓝 p, y.2.2.1 ≠ 0 :=
    (continuousAt_snd (p := p)).snd.fst.tendsto.eventually_ne one_ne_zero
  have ht : Tendsto (fun y : Space Z × Space Z => (y.1,q y)) (𝓝 p) (𝓝 0) :=
    continuousAt_fst.tendsto.prodMk_nhds hq'
  filter_upwards [hy,ht.eventually hF] with y hn hc
  have hs : ContDiffAt ℝ ∞ (fun z : Space Z × Space Z => z.2.2.1) y :=
    contDiffAt_snd.snd.fst
  have hd := hs.smul (hc.comp y (contDiffAt_fst.prodMk (hq hn)))
  apply hd.congr_of_eventuallyEq
  filter_upwards with u
  norm_num [coneLift,Laurent.extend,q,uncurry,Function.comp_def]

end
end OnePatch.Physical.Geometry.Contour

