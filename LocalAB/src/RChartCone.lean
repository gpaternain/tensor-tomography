import RChartAcceleration
import ConeMarked

/-! The normal chart acceleration in the actual transport equation.
A single extension suffices independently of any cell estimate. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory Boxes OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {T₀ ρ r : ℝ}
    {P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ}
    {L : (ℝ × Z) →L[ℝ] H} {W : Space Z × H → ℂ}
    {F : Space Z → ℝ × Z → ℂ}

omit [IsScalarTower ℝ ℂ H] in
theorem Extension.cone_regular (g : Extension T₀ ρ r F P L W) :
    ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      ContDiffAt ℝ ∞ (coneLift F) y := by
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

/- Transport on the image of the sphere follows from the frame law
and the extension already needed for the contour construction. -/
omit [IsScalarTower ℝ ℂ H] in
theorem FrameTransport.one_motion (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hc : Extension T₀ ρ r (C.difference w a) P L W) :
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
  filter_upwards [T.cone_motion h b hb hσ,ht.eventually hc.cone_regular,
    ht.eventually eq.eventuallyEq_nhds,(continuousAt_fst (p := p)).tendsto.eventually
      he.eventuallyEq_nhds] with z hz' hd h₁ h₂
  rw [h₁.fderiv_eq,cov,h₂.fderiv_eq,h₂.self_of_nhds]
  exact hz' ((hd.differentiableAt (by simp)).congr_of_eventuallyEq h₁.symm)


variable {Γ : Acceleration Z}

omit [IsScalarTower ℝ ℂ H] in
theorem FrameTransport.realized_cone (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hA : T.Realized C Γ)
    (hc : Extension T₀ ρ r (C.difference w a) P L W) :
    ∃ (B : Space Z → Space Z →ₗ[ℝ] Space Z →ₗ[ℝ] ℂ) (r₀ : ℝ),
      0 < r₀ ∧ r₀ ≤ r ∧ MarkedEquation r₀ (C.difference w a) Γ B := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hm := T.matrix_invertible h
  have hacc := hA.motion
  obtain ⟨B,hsrc⟩ := T.cone_source h a hσ hm
  let F := C.difference w a
  let U := {z | DifferentiableAt ℝ (coneLift F) (T.forward C.χ z) ∧
      fderiv ℝ (coneLift F) (T.forward C.χ z)
        ((T.forward C.χ z).2,diagonalAcceleration Γ (T.forward C.χ z).1 (T.forward C.χ z).2) =
      B (T.forward C.χ z).1 (T.forward C.χ z).2 (T.forward C.χ z).2}
  have hu : U ∈ 𝓝 p := by
    have e : T.forward C.χ p = (0,(0,1,0)) := by
      have r : T.forward C.χ p = (C.χ p.1,(C.v p).2.1,(C.v p).1,(C.v p).2.2) := by
        rw [h.frame]
        rfl
      rw [r,h.center,h.axis]
      rfl
    have ht : Tendsto (T.forward C.χ) (𝓝 p) (𝓝 (0,(0,1,0))) := by
      rw [← e]
      exact (T.forward_derivative (z := p) C.smooth.self_of_nhds
        hσ.self_of_nhds).1.continuousAt.tendsto
    change ∀ᶠ z in 𝓝 p, z ∈ U
    filter_upwards [hacc,hsrc,T.one_motion h a ha hσ hc,
      ht.eventually hc.cone_regular] with z h₁ h₂ h₃ hd
    refine ⟨hd.differentiableAt (by simp),?_⟩
    change fderiv ℝ (coneLift F) (T.forward C.χ z)
      ((T.forward C.χ z).2, Γ (C.χ z.1) (T.matrix C.χ z.1 (c.θ z.2).val)
        (T.matrix C.χ z.1 (c.θ z.2).val)) =
      B (C.χ z.1) (T.matrix C.χ z.1 (c.θ z.2).val) (T.matrix C.χ z.1 (c.θ z.2).val)
    rw [h₁,h₂]
    exact h₃
  have ht : ∀ᶠ y in 𝓝 ((0 : Space Z),((0,1,0) : Space Z)),
      DifferentiableAt ℝ (coneLift F) y ∧
      fderiv ℝ (coneLift F) y (y.2,diagonalAcceleration Γ y.1 y.2) = B y.1 y.2 y.2 := by
    filter_upwards [T.cone_cover h hσ hm hu] with y hy
    obtain ⟨z,hz,t,ht,eq⟩ := hy
    dsimp only [U,Set.mem_setOf_eq] at hz
    rw [eq] at hz
    exact cone_scale ht.ne' hz.1 hz.2
  obtain ⟨D,hD,G,hG,sub⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨r₀,hr₀,hs⟩ := Metric.mem_nhds_iff.mp hD
  refine ⟨B,min r₀ r,lt_min hr₀ hc.patch,min_le_right _ _,?_⟩
  intro x hx
  have hx' := hs (ball_subset_ball (min_le_left _ _) hx)
  filter_upwards [hG] with v hv
  exact sub (show (x,v) ∈ D ×ˢ G from ⟨hx',hv⟩)

end
end OnePatch.Physical.Geometry.Contour
