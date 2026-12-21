import NRAtlas

/-!
# Full ray coordinates on an enlargement

An entry point and its incoming direction give 2(n−1) real parameters.
Together with time they recover the unit state locally, so the differential
is invertible by the rank computation in nonsingularN. Along a ray, a
common omitted pole gives one velocity chart from end to end.
-/

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] {p : Vel E} {g : Frame E}
    {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ} {R : ℝ}

def phaseN (p : Vel E) (z : E × (AnglesN E)) : E × E := (z.1,(anglesToN p z.2).val)
def readPhaseN (p : Vel E) (z : E × E) : E × (AnglesN E) := (z.1,anglesFromN p z.2)
def motionN (p : Vel E) (g : Frame E) (z : E × (AnglesN E)) : E × (AnglesN E) :=
  fderiv ℝ (readPhaseN p) (phaseN p z) (geodesicField g (phaseN p z))

theorem phase_smoothN (p : Vel E) : ContDiff ℝ ∞ (phaseN p) :=
  contDiff_fst.prodMk (((angles_analyticN p).of_le (by simp)).comp contDiff_snd)

theorem read_smoothN (p : Vel E) {z : E × E} (hv : ‖z.2‖ = 1) (hn : z.2 ≠ p.val) :
    ContDiffAt ℝ ∞ (readPhaseN p) z :=
  contDiffAt_fst.prodMk ((angles_smoothN p hv hn).comp z contDiffAt_snd)

theorem read_phaseN (p : Vel E) (z : E × (AnglesN E)) : readPhaseN p (phaseN p z) = z :=
  Prod.ext rfl (angles_leftN p _)

theorem phase_readN (p : Vel E) {z : E × E} (hv : ‖z.2‖ = 1) (hn : z.2 ≠ p.val) :
    phaseN p (readPhaseN p z) = z := Prod.ext rfl (angles_rightN p hv hn)

theorem phase_immersionN (p : Vel E) (v : (AnglesN E)) :
    Injective (fderiv ℝ (fun u => (anglesToN p u).val) v) :=
  injective_differential ((angles_analyticN p).differentiable (by simp) v)
    ((angles_smoothN p (anglesToN p v).property (angles_avoidN p v)).differentiableAt (by simp))
    (Eventually.of_forall (angles_leftN p))

omit [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] in
private theorem sphere_curveN (v b : E) (hv : ‖v‖ = 1) (hb : ⟪v,b⟫ = 0) :
    ∃ c : ℝ → E, c 0 = v ∧ HasDerivAt c b 0 ∧ ∀ᶠ t in 𝓝 0, ‖c t‖ = 1 := by
  let f := fun t : ℝ => v + t • b
  have f0 : f 0 = v := by simp [f]
  have df : HasDerivAt f b 0 := by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add v
  have dn : HasDerivAt (fun t => ‖f t‖ ^ 2) 0 0 := by simpa only [f0,hb,mul_zero] using df.norm_sq
  have dr : HasDerivAt (fun t => (Real.sqrt (‖f t‖ ^ 2))⁻¹) 0 0 := by
    simpa only [zero_div,neg_zero] using (dn.sqrt (by simp [f0,hv])).inv (by simp [f0,hv])
  refine ⟨fun t => (Real.sqrt (‖f t‖ ^ 2))⁻¹ • f t,by simp [f0,hv],?_,?_⟩
  · simpa [f0,hv] using dr.smul df
  · filter_upwards [df.continuousAt.eventually_ne (show f 0 ≠ 0 by rw [f0]; exact norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))] with t ht
    rw [Real.sqrt_sq (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]

theorem motion_liftN (p : Vel E) (g : Frame E) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) (z : E × (AnglesN E)) :
    fderiv ℝ (phaseN p) z (motionN p g z) = geodesicField g (phaseN p z) := by
  let y := phaseN p z
  let b := geodesicField g y
  have hv : ‖y.2‖ = 1 := (anglesToN p z.2).property
  have hn : y.2 ≠ p.val := angles_avoidN p z.2
  obtain ⟨c,hc,dc,nc⟩ := sphere_curveN y.2 b.2 hv (by change ⟪y.2,-g.Γ y.1 y.2 y.2⟫ = 0; rw [inner_neg_right,skew,neg_zero])
  let C := fun t : ℝ => (y.1 + t • b.1,c t)
  have C0 : C 0 = y := by simp [C,hc]
  have dC : HasDerivAt C b 0 :=
    (show HasDerivAt (fun t : ℝ => y.1 + t • b.1) b.1 0 by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b.1).const_add y.1).prodMk dc
  have dr := ((read_smoothN p hv hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dC C0.symm
  have h0 : z = (readPhaseN p ∘ C) 0 := by rw [comp_apply,C0]; exact (read_phaseN p z).symm
  have dp := (((phase_smoothN p).differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 dr h0
  have he : phaseN p ∘ readPhaseN p ∘ C =ᶠ[𝓝 0] C := by
    filter_upwards [nc,dc.continuousAt.eventually_ne (hc.trans_ne hn)] with t ht hn'
    exact phase_readN p (z := C t) ht hn'
  exact dp.unique (dC.congr_of_eventuallyEq he)

theorem motion_componentsN (p : Vel E) (g : Frame E) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) (z : E × (AnglesN E)) :
    (motionN p g z).1 = g.σ z.1 (anglesToN p z.2).val ∧
    fderiv ℝ (fun v => (anglesToN p v).val) z.2 (motionN p g z).2 = -(g.Γ z.1 (anglesToN p z.2).val (anglesToN p z.2).val) := by
  have he := motion_liftN p g skew z
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk ((((angles_analyticN p).differentiable (by simp)) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  rw [show fderiv ℝ (phaseN p) z = _ from h.fderiv] at he
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

variable {q₀ : Vel E × Vel E} {d : RaySpace q₀} {z : E × (AnglesN E)} {s : ℝ}

def clockN (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (p : Vel E) (z : E × (AnglesN E)) : ℝ :=
  -(times φ ρ (phaseN p z)).1

def rayKeyN (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (q₀ : Vel E × Vel E)
    (p : Vel E) := rayLabel φ ρ R q₀ ∘ (angularChartN p).lift

def localRayN (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) := (rayAtlasN d).coord ∘ rayKeyN φ ρ R q₀ p

def markedN (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) (z : E × (AnglesN E)) := (clockN φ ρ p z, localRayN φ ρ R p d z)

def GoodN (φ : ℝ × (E × E) → E × E) (ρ : E → ℝ) (R : ℝ) (p : Vel E)
    (d : RaySpace q₀) (z : E × (AnglesN E)) : Prop :=
  ρ z.1 < 0 ∧ (rayAtlasN d).block ∈ 𝓝 (rayKeyN φ ρ R q₀ p z)

namespace Surround
variable (h : Surround g φ ρ R q₀)
include h

theorem key_contN (p : Vel E) (hz : ρ z.1 < 0) :
    ContinuousAt (rayKeyN φ ρ R q₀ p) z := by
  have hc : Continuous (fun u => anglesToN p u) :=
    ((angles_analyticN p).continuous).subtype_mk _
  have hl : Continuous (angularChartN p).lift := continuous_fst.prodMk (hc.comp continuous_snd)
  exact (h.cont (z := (angularChartN p).lift z) hz).comp (f := (angularChartN p).lift) hl.continuousAt

theorem nearN (hz : GoodN φ ρ R p d z) : ∀ᶠ y in 𝓝 z, GoodN φ ρ R p d y := by
  filter_upwards [(h.continuous.comp (continuous_fst (Y := (AnglesN E)))).continuousAt.eventually
    (gt_mem_nhds hz.1), (h.key_contN p hz.1).eventually (eventually_eventually_nhds.mpr hz.2)] with y hy hy'
  exact ⟨hy,hy'⟩

theorem key_pairN (p : Vel E) (hz : ρ z.1 < 0) :
    rayPair (rayKeyN φ ρ R q₀ p z) = encodeRay R (entry φ ρ (phaseN p z)) :=
  h.pair (z := (angularChartN p).lift z) hz

theorem regularN (hz : GoodN φ ρ R p d z) :
    ContDiffAt ℝ ∞ (markedN φ ρ R p d) z := by
  have ht := h.time (phaseN p z) hz.1 (anglesToN p z.2).property
  have hc : ContDiffAt ℝ ∞ (clockN φ ρ p) z :=
    (ht.smooth.comp z (phase_smoothN p).contDiffAt).fst.neg
  have he : ContDiff ℝ ∞ (encodeRay (E := E) R) :=
    (contDiff_const.smul contDiff_fst).prodMk contDiff_snd
  have ha := he.contDiffAt.comp z (ht.enter.comp z (phase_smoothN p).contDiffAt)
  have hh : ContDiffAt ℝ ∞ (rayReadN d) (rayPair (rayKeyN φ ρ R q₀ p z)) :=
    rayRead_smoothN _ _ (mem_of_mem_nhds hz.2)
  rw [h.key_pairN p hz.1] at hh
  refine hc.prodMk ((hh.comp z ha).congr_of_eventuallyEq ?_)
  filter_upwards [h.nearN hz] with y hy
  exact congrArg (rayReadN d) (h.key_pairN p hy.1)

theorem read_velocityN {u : E × E} (hu : ‖u.2‖ = 1) (hs : ρ (φ (s,u)).1 < 0)
    (hn : (φ (s,u)).2 ≠ p.val) :
    HasDerivAt (fun r => readPhaseN p (φ (r,u))) (motionN p g (readPhaseN p (φ (s,u)))) s := by
  have hv := (h.speed s u).trans hu
  rw [motionN,phase_readN p hv hn]
  exact ((read_smoothN p hv hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    (h.ode s u hs hu)

theorem advanceN (hz : ρ z.1 < 0)
    (hs : s ∈ Ioo (times φ ρ (phaseN p z)).1 (times φ ρ (phaseN p z)).2)
    (hn : (φ (s,phaseN p z)).2 ≠ p.val) :
    markedN φ ρ R p d (readPhaseN p (φ (s,phaseN p z))) =
      (clockN φ ρ p z + s,localRayN φ ρ R p d z) := by
  have hu : ‖(phaseN p z).2‖ = 1 := (anglesToN p z.2).property
  have hv := (h.speed s _).trans hu
  have ht := h.time (phaseN p z) hz hu
  have hx : ρ (readPhaseN p (φ (s,phaseN p z))).1 < 0 := ht.span.2.2.2.2 s hs
  refine Prod.ext ?_ (congrArg (rayAtlasN d).coord (rayPair_injective ?_))
  · change clockN _ _ _ _ = clockN _ _ _ _ + _
    rw [clockN,phase_readN p hv hn,ht.shift s hs,clockN]
    simp only
    ring
  · rw [h.key_pairN p hx,h.key_pairN p hz,phase_readN p hv hn,ht.constant s hs]

theorem straightN (hz : GoodN φ ρ R p d z) :
    fderiv ℝ (markedN φ ρ R p d) z (motionN p g z) = (1,0) := by
  let u := phaseN p z
  let c := fun r => readPhaseN p (φ (r,u))
  have hv : ‖u.2‖ = 1 := (anglesToN p z.2).property
  have hn : (φ (0,u)).2 ≠ p.val := by rw [h.init]; exact angles_avoidN p z.2
  have he : c 0 = z := by unfold c; rw [h.init]; exact read_phaseN _ _
  have hc : HasDerivAt c (motionN p g z) 0 := by
    have hh : HasDerivAt c (motionN p g (c 0)) 0 :=
      h.read_velocityN hv (by rw [h.init]; exact hz.1) hn
    rwa [he] at hh
  have hd := ((h.regularN hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc he.symm
  have hb : HasDerivAt (fun r : ℝ => (clockN φ ρ p z + r,localRayN φ ρ R p d z)) (1,0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add _).prodMk (hasDerivAt_const _ _)
  refine hd.unique (hb.congr_of_eventuallyEq ?_)
  have ct : Continuous (fun r => (φ (r,u)).2) :=
    h.smooth.continuous.snd.comp (continuous_id.prodMk continuous_const)
  have ht := (h.time u hz.1 hv).span
  filter_upwards [Ioo_mem_nhds ht.1 ht.2.1,ct.continuousAt.eventually_ne hn] with r hr hr'
  exact h.advanceN hz.1 hr hr'

theorem restoreN (hz : GoodN φ ρ R p d z) :
    φ ((markedN φ ρ R p d z).1,decodeRay R (rayWriteN d (markedN φ ρ R p d z).2)) = phaseN p z := by
  change φ (clockN φ ρ p z,decodeRay R (rayWriteN d ((rayAtlasN d).coord (rayKeyN φ ρ R q₀ p z)))) = _
  rw [show rayWriteN d ((rayAtlasN d).coord (rayKeyN φ ρ R q₀ p z)) =
    rayPair (rayKeyN φ ρ R q₀ p z) from rayWrite_readN d _ (mem_of_mem_nhds hz.2)]
  have he : decodeRay R (rayPair (rayKeyN φ ρ R q₀ p z)) = entry φ ρ (phaseN p z) :=
    h.decode (z := (angularChartN p).lift z) hz.1
  rw [he,clockN,entry,h.law,add_neg_cancel,h.init]

theorem nonsingularN [FiniteDimensional ℝ E] (hz : GoodN φ ρ R p d z) :
    (fderiv ℝ (markedN φ ρ R p d) z).IsInvertible := by
  let A := markedN φ ρ R p d
  let B := fun y : ℝ × (RayDim E) => φ (y.1,decodeRay R (rayWriteN d y.2))
  have hd : ContDiff ℝ ∞ (decodeRay (E := E) R) :=
    (contDiff_const.smul contDiff_fst).prodMk contDiff_snd
  have hb : ContDiff ℝ ∞ B :=
    h.smooth.comp (contDiff_fst.prodMk (hd.comp ((rayWrite_smoothN d).comp contDiff_snd)))
  have he : ∀ᶠ y in 𝓝 z, (readPhaseN p ∘ B) (A y) = y := by
    filter_upwards [h.nearN hz] with y hy
    exact (congrArg (readPhaseN p) (h.restoreN hy)).trans (read_phaseN p y)
  have hr : ContDiffAt ℝ ∞ (readPhaseN p) (B (A z)) := by
    rw [show B (A z) = phaseN p z from h.restoreN hz]
    exact read_smoothN _ (anglesToN p z.2).property (angles_avoidN p z.2)
  have hi := injective_differential ((h.regularN hz).differentiableAt (by simp))
    ((hr.comp (A z) hb.contDiffAt).differentiableAt (by simp)) he
  have hm : Module.finrank ℝ (E × (AnglesN E)) = Module.finrank ℝ (ℝ × (RayDim E)) := by
    have dim := Fact.out (p := Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)
    simp only [Module.finrank_prod,Module.finrank_self,AnglesN,RayDim,finrank_euclideanSpace_fin]
    omega
  let L := (fderiv ℝ A z).toLinearMap
  let e := L.linearEquivOfInjective hi hm
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

theorem shootN (d : RaySpace q₀) (hz : ρ z.1 < 0) (hs : 0 < s)
    (hb : s < (times φ ρ (phaseN p z)).2)
    (hn : (φ (s,phaseN p z)).2 ≠ p.val) :
    ExponentialAt (fun v => (anglesToN p v).val) (clockN φ ρ p) (localRayN φ ρ R p d)
      z (readPhaseN p (φ (s,phaseN p z))) s := by
  let u := phaseN p z
  let a := (s,z.2)
  let j := fun y : ℝ × (AnglesN E) => (z.1,y.2)
  let S := fun y : ℝ × (AnglesN E) => φ (y.1,phaseN p (j y))
  have hi : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_snd
  have ht := h.time u hz (anglesToN p z.2).property
  have hv : ‖u.2‖ = 1 := (anglesToN p z.2).property
  have hw : ‖(S a).2‖ = 1 := (h.speed s u).trans hv
  have hc : ContDiff ℝ ∞ S := h.smooth.comp (contDiff_fst.prodMk ((phase_smoothN p).comp hi))
  refine ⟨readPhaseN p ∘ S, expFlow φ z.1,rfl,?_,?_,?_,?_⟩
  · exact ((read_smoothN p hw hn).comp a hc.contDiffAt).differentiableAt (by simp)
  · have hu : u.2 ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
    exact (expFlow_nonzero_smooth h.toUnitEvolution z.1 _ (smul_ne_zero hs.ne' hu)).differentiableAt (by simp)
  · refine h.nc u hz hv s hs ?_
    intro t hh
    exact ht.span.2.2.2.2 _ ⟨ht.span.1.trans_le hh.1,lt_of_le_of_lt hh.2 hb⟩
  · have hc' : ContinuousAt (fun y => times φ ρ (phaseN p (j y))) a :=
      by
        have hh : ContDiffAt ℝ ∞ (times φ ρ) ((phaseN p ∘ j) a) := ht.smooth
        exact (hh.comp a ((phase_smoothN p).comp hi).contDiffAt).continuousAt
    have hs' : ContinuousAt (fun y : ℝ × (AnglesN E) => y.1) a := continuous_fst.continuousAt
    filter_upwards [hs'.eventually (lt_mem_nhds hs),
      (hc'.snd.sub hs').eventually (lt_mem_nhds (sub_pos.mpr hb)),
      hc.continuous.snd.continuousAt.eventually_ne (show (S a).2 ≠ p.val from hn)] with y hy hy' hn'
    have ht' := h.time (phaseN p (j y)) hz (anglesToN p y.2).property
    refine ⟨h.advanceN (z := j y) hz ⟨ht'.span.1.trans hy,sub_pos.mp hy'⟩ hn',?_⟩
    change (S y).1 = expFlow φ _ _
    rw [expFlow,norm_smul,Real.norm_of_nonneg (show 0 < y.1 from hy).le,
      (anglesToN p y.2).property,mul_one,inv_smul_smul₀ (ne_of_gt hy)]
    rfl

theorem transverseN [FiniteDimensional ℝ E] {x : E × E} {t u : ℝ}
    (hx : ρ x.1 < 0) (hv : ‖x.2‖ = 1) (hn : ∀ r, (φ (r,x)).2 ≠ p.val)
    (ht : t ∈ Ioo (times φ ρ x).1 (times φ ρ x).2)
    (hu : u ∈ Ioo (times φ ρ x).1 (times φ ρ x).2)
    (gt : GoodN φ ρ R p d (readPhaseN p (φ (t,x))))
    (gu : GoodN φ ρ R p d (readPhaseN p (φ (u,x))))
    (htu : t < u) :
    Transverse (fderiv ℝ (localRayN φ ρ R p d) (readPhaseN p (φ (t,x))))
      (fderiv ℝ (localRayN φ ρ R p d) (readPhaseN p (φ (u,x)))) := by
  let a := readPhaseN p (φ (t,x))
  have he : phaseN p a = φ (t,x) := phase_readN p ((h.speed t x).trans hv) (hn t)
  have hs : φ (u-t,phaseN p a) = φ (u,x) := by rw [he,h.law,add_sub_cancel]
  have hd : u-t < (times φ ρ (phaseN p a)).2 := by
    rw [he,(h.time x hx hv).shift t ht]
    exact sub_lt_sub_right hu.2 _
  have hj := h.shootN (p := p) (z := a) d gt.1 (sub_pos.mpr htu) hd
    (by rw [hs]; exact hn u)
  rw [hs] at hj
  exact transverse_of_exp (fun v => (anglesToN p v).property)
    ((angles_analyticN p).differentiable (by simp) a.2)
    (phase_immersionN p a.2) (sub_pos.mpr htu).ne'
    ((h.regularN gt).differentiableAt (by simp)) ((h.regularN gu).differentiableAt (by simp))
    (h.nonsingularN gu) hj

theorem constantN {x : E × Vel E} (hx : ρ x.1 < 0)
    {t : ℝ} (ht : t ∈ Ioo (times φ ρ (x.1,x.2.val)).1 (times φ ρ (x.1,x.2.val)).2)
    (hn : (φ (t,x.1,x.2.val)).2 ≠ p.val) :
    rayKeyN φ ρ R q₀ p (readPhaseN p (φ (t,x.1,x.2.val))) = rayLabel φ ρ R q₀ x := by
  have hu := (h.speed t (x.1,x.2.val)).trans x.2.property
  have ht' := h.time (x.1,x.2.val) hx x.2.property
  have hr : ρ (readPhaseN p (φ (t,x.1,x.2.val))).1 < 0 := ht'.span.2.2.2.2 _ ht
  apply rayPair_injective
  rw [h.key_pairN p hr,h.pair hx,phase_readN p hu hn,ht'.constant t ht]

theorem coverN {x y : E × Vel E} (hx : ρ x.1 < 0) (hy : ρ y.1 < 0)
    (he : rayLabel φ ρ R q₀ y = rayLabel φ ρ R q₀ x)
    (hn : ∀ t, (φ (t,x.1,x.2.val)).2 ≠ p.val) :
    ∃ t ∈ Ioo (times φ ρ (x.1,x.2.val)).1 (times φ ρ (x.1,x.2.val)).2,
      (angularChartN p).lift (readPhaseN p (φ (t,x.1,x.2.val))) = y := by
  have hh : entry φ ρ (x.1,x.2.val) = entry φ ρ (y.1,y.2.val) := by
    rw [← h.decode (z := x) hx,← h.decode (z := y) hy,he]
  obtain ⟨t,ht,ht'⟩ := h.toUnitEvolution.meet hx x.2.property hy y.2.property hh
  have hu := (h.speed t (x.1,x.2.val)).trans x.2.property
  have hp := (phase_readN p hu (hn t)).trans ht'
  exact ⟨t,ht,Prod.ext (congrArg (@Prod.fst E E) hp) (Subtype.ext (congrArg (@Prod.snd E E) hp))⟩

/-- Construct the ray chart from a surrounding flow with no conjugate points. -/
theorem coordinatesN [FiniteDimensional ℝ E] {K : Set E} (dim : 3 ≤ Module.finrank ℝ E)
    (hK : IsCompact K) (hsub : closedBall (0:E) 1 ⊆ interior K)
    (hi : ∀ x ∈ K, ρ x < 0) (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0) :
    HasCoordinatesN g := by
  refine ⟨K,q₀,rayLabel φ ρ R q₀,hK,hsub,
    fun x hx => (h.cont (z := x) (hi _ hx.1)).continuousWithinAt,?_⟩
  rintro d _ ⟨x,hx,rfl⟩ hd
  let y := (x.1,x.2.val)
  have hy : ρ y.1 < 0 := hi _ hx.1
  have hv : ‖y.2‖ = 1 := x.2.property
  have ht := (h.time y hy hv).span
  have hc : ContDiff ℝ ∞ (fun t => φ (t,y)) := h.smooth.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨p,hn⟩ := missing_poleN dim
    (fun t => (φ (t,y)).2) hc.snd
  obtain ⟨a,b,hab,ha,hb,hall⟩ := trim_interval hK.isClosed (fun t => (φ (t,y)).1)
    hc.continuous.fst (by change (φ (0,y)).1 ∈ K; rw [h.init]; exact hx.1) ht.1 ht.2.1
    (fun h' => (hi _ h').ne ht.2.2.1) (fun h' => (hi _ h').ne ht.2.2.2.1)
  let c := fun t => readPhaseN p (φ (t,y))
  have labels : ∀ t ∈ Icc a b, rayKeyN φ ρ R q₀ p (c t) = rayLabel φ ρ R q₀ x :=
    fun t h' => h.constantN (x := x) hy (hab h') (hn t)
  have good (t : ℝ) (h' : t ∈ Ioo a b) : GoodN φ ρ R p d (c t) := by
    refine ⟨ht.2.2.2.2 t (hab (Ioo_subset_Icc_self h')),?_⟩
    rw [labels t (Ioo_subset_Icc_self h')]
    exact hd
  refine ⟨angularChartN p,⟨⟨a,b,c,motionN p g,clockN φ ρ p,
    fun z => (motion_componentsN p g skew z).1,fun z => (motion_componentsN p g skew z).2,
    ?_,ha,hb,fun t h' => h.read_velocityN hv (ht.2.2.2.2 t (hab h')) (hn t),labels,
    fun t h' => h.key_contN p (good t h').1,
    fun t h' => (h.nearN (good t h')).mono fun _ hh => h.regularN hh,
    fun t h' => h.nonsingularN (good t h'),
    fun t h' => (h.nearN (good t h')).mono fun _ hh => h.straightN hh,?_⟩⟩⟩
  · intro w hw he
    obtain ⟨t,hti,he'⟩ := h.coverN (x := x) (y := w) hy (hi _ hw.1) he hn
    exact ⟨t,hall t hti (by rw [← he'] at hw; exact hw.1),he'⟩
  · intro t ht' u hu hne v w hev
    have ht₁ := hab (Ioo_subset_Icc_self ht')
    have hu₁ := hab (Ioo_subset_Icc_self hu)
    rcases lt_or_gt_of_ne hne with htu|hut
    · exact h.transverseN hy hv hn ht₁ hu₁ (good t ht') (good u hu) htu v w hev
    · exact (h.transverseN hy hv hn hu₁ ht₁ (good u hu) (good t ht') hut w v hev.symm).symm

end Surround

end
end OnePatch.Physical.Geometry.Contour
