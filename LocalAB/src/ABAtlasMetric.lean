import ABAtlas

/-! Obtaining the local chart, smooth frame, geodesic vector field and
a marked integral curve directly from a metric on an open set. -/
namespace OnePatch.Physical.Geometry.Contour.LocalAtlas
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

private theorem local_curve {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {G : Y → Y} {z : Y}
    (h : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ G y) :
    ∃ γ : ℝ → Y, γ 0 = z ∧ ∀ᶠ t in 𝓝 0, HasDerivAt γ (G (γ t)) t := by
  obtain ⟨H,hs,he⟩ := smooth_germ h
  let b : ContDiffBump z := ⟨1,2,by norm_num,by norm_num⟩
  let F := fun y => b y • H y
  have hF : G =ᶠ[𝓝 z] F := by
    filter_upwards [he,b.eventuallyEq_one] with y hy hb
    rw [hy,show F y = b y • H y from rfl,show b y = 1 from hb,one_smul]
  letI := FiniteDimensional.complete ℝ Y
  obtain ⟨φ,_,h0,hd⟩ := autonomous F (b.contDiff.smul hs) b.hasCompactSupport.smul_right
  have ht : Tendsto (fun t => φ (t,z)) (𝓝 0) (𝓝 z) := by
    simpa only [h0] using (hd z 0).continuousAt.tendsto
  refine ⟨fun t => φ (t,z),h0 z,?_⟩
  filter_upwards [ht.eventually hF] with t ht'
  rw [ht']
  exact hd z t

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {σ : E → E →L[ℝ] E} {U : Set E} {x : E}
    {A : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- Smoothness of the Levi-Civita coefficients is local. A retraction
into the frame domain permits use of the global Koszul formula. -/
theorem levi_smooth (ho : IsOpen U) (hx : x ∈ U)
    (hs : ContDiffOn ℝ ∞ σ U) (hi : ∀ y ∈ U, (σ y).IsInvertible) :
    ContDiffAt ℝ ∞ (leviFrame σ).Γ x := by
  obtain ⟨r,hr,hU⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let j := fun y => x + b y • (y - x)
  have hj : ContDiff ℝ ∞ j := contDiff_const.add
    (b.contDiff.smul (contDiff_id.sub contDiff_const))
  have hm (y : E) : j y ∈ U := by
    apply hU
    rw [mem_closedBall,dist_eq_norm]
    simp only [j,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg b.nonneg]
    by_cases h : dist y x ≤ r
    · rw [dist_eq_norm] at h
      exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans h
    · rw [b.zero_of_le_dist (le_of_not_ge h),zero_mul]
      exact hr.le
  have he : σ =ᶠ[𝓝 x] σ ∘ j := by
    filter_upwards [b.eventuallyEq_one] with y hy
    simp [j,show b y = 1 from hy]
  have ht : ContDiff ℝ ∞ (σ ∘ j) := contDiff_iff_contDiffAt.mpr fun y =>
    (hs.contDiffAt (ho.mem_nhds (hm y))).comp y hj.contDiffAt
  exact (leviFrame_smooth ht (fun y => hi _ (hm y))).contDiffAt.congr_of_eventuallyEq
    (leviFrame_congr he)

variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] (a : Vel E)

/-- The field transports the actual unit velocity by the geodesic equation. -/
theorem transport_lift (σ : E → E →L[ℝ] E) (z : E × Coordinates E) :
    fderiv ℝ (fun y : E × Coordinates E => (y.1,((chart a).θ y.2).val)) z
      ((transport a σ).X z) = geodesicField (leviFrame σ) (z.1,((chart a).θ z.2).val) := by
  let T := transport a σ
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    ((((chart a).analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt).comp z hasFDerivAt_snd)
  change fderiv ℝ (fun y : E × Coordinates E => (y.1,((chart a).θ y.2).val)) z (T.X z) = _
  simp only [Function.comp_apply] at hd
  rw [hd.fderiv]
  exact Prod.ext (T.base z) (T.turn z)

theorem transport_smooth {z : E × Coordinates E} (hs : ContDiffAt ℝ ∞ σ z.1)
    (hg : ContDiffAt ℝ ∞ (leviFrame σ).Γ z.1) : ContDiffAt ℝ ∞ (transport a σ).X z := by
  let L := coordEquiv E
  let y := fun w : E × Coordinates E => (w.1,L w.2)
  have hy : ContDiffAt ℝ ∞ y z :=
    contDiffAt_fst.prodMk (L.contDiff.contDiffAt.comp z contDiffAt_snd)
  let q := phaseN a ∘ y
  have hq : ContDiffAt ℝ ∞ q z := (phase_smoothN a).contDiffAt.comp z hy
  have hc : ContDiffAt ℝ ∞ (geodesicField (leviFrame σ)) (q z) := by
    exact ((hs.comp (q z) contDiffAt_fst).clm_apply contDiffAt_snd).prodMk
      (((hg.comp (q z) contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg
  have hd : ContDiffAt ℝ ∞ (readPhaseN a) (q z) :=
    read_smoothN a (anglesToN a _).property (angles_avoidN a _)
  have hY : ContDiffAt ℝ ∞ (motionN a (leviFrame σ) ∘ y) z :=
    ((hd.fderiv_right (m := ∞) (by simp)).comp z hq).clm_apply (hc.comp z hq)
  exact hY.fst.prodMk (L.symm.contDiff.contDiffAt.comp z hY.snd)

/-- The hypotheses for a local chart at an arbitrary marked unit velocity.
The first component of the velocity field is the original coordinate
velocity w. No global hypothesis is used. -/
theorem metric_coordinates (ho : IsOpen U) (hA : SmoothMetric A U)
    (hx : x ∈ U) (w : E) (hw : A x w w = 1) :
    ∃ (pole : Vel E) (v : Coordinates E),
      let c := chart pole
      let T := transport pole (metricFrame A U)
      (T.X (x,v)).1 = w ∧
      AnalyticAt ℝ c.radial (c.θ v).val ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T.g.σ y) ∧
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ T.g.Γ y) ∧
      (T.g.σ x).IsInvertible ∧
      ∃ γ : ℝ → E × Coordinates E, γ 0 = (x,v) ∧
        ∀ᶠ t in 𝓝 0, HasDerivAt γ (T.X (γ t)) t := by
  let σ := metricFrame A U
  obtain ⟨hs,hi,he⟩ := metricFrame_spec hA
  let u := (σ x).inverse w
  have hu : σ x u = w := by
    symm
    exact (hi x hx).inverse_apply_eq.mp rfl
  have hnorm : ‖u‖ = 1 := by
    have h : A x (σ x u) (σ x u) = ⟪u,u⟫ := he x hx u u
    rw [hu,hw,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow,← h])
  let pole : Vel E := ⟨-u,by rw [norm_neg,hnorm]⟩
  have hv : u ≠ pole.val :=
    (self_ne_neg ℝ E).mpr (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))
  obtain ⟨v,hv⟩ := chart_covers pole ⟨u,hnorm⟩ hv
  let T := transport pole σ
  have hσ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ σ y :=
    (ho.eventually_mem hx).mono fun _ hy => hs.contDiffAt (ho.mem_nhds hy)
  have hΓ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (leviFrame σ).Γ y :=
    (ho.eventually_mem hx).mono fun _ hy => levi_smooth ho hy hs hi
  refine ⟨pole,v,?_,chart_analytic pole v,hσ,hΓ,hi x hx,?_⟩
  · rw [T.base]
    change σ x ((chart pole).θ v).val = w
    rw [hv]
    exact hu
  · apply local_curve
    filter_upwards [(continuousAt_fst (p := (x,v))).tendsto.eventually (ho.eventually_mem hx)]
      with z hz
    exact transport_smooth pole (hs.contDiffAt (ho.mem_nhds hz)) (levi_smooth ho hz hs hi)

#print axioms transport_lift
#print axioms metric_coordinates
end
end OnePatch.Physical.Geometry.Contour.LocalAtlas
