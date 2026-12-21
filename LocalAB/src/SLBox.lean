import SLLabel
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Metric Topology Function
open OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

private theorem local_value {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f 0 t) : ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (f := f) (fun _ hx => (show HasDerivAt f 0 _ from h hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (show HasDerivAt f 0 _ from h hx).deriv) ht (mem_ball_self hr)

/-- A punctured regular trajectory gives a tube inside an arbitrary
neighbourhood.  Its two end bands may be taken arbitrarily close to zero. -/
theorem small_label_box {ι : Type} (R : LocalSpray Plane ι) (ε : ℝ)
    (ivp : SmoothIVP (Plane × Plane))
    (D0 : Set ((ℝ × Plane) × Plane)) (hd : D0 ∈ 𝓝 0)
    (O0 : Set ((ℝ × Plane) × Plane)) (ho : IsOpen O0)
    (c : ℝ → ((ℝ × Plane) × Plane)) (hc : c 0 = 0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt c (R.field ε (c t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → c t ∈ O0) :
    ∃ D O L s t, LabelBox R ε D O L s t ∧ D ⊆ D0 ∧ O ⊆ O0 ∧
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) := by
  obtain ⟨L,hL,hL0,hInv,hInj⟩ := local_spray_label R ε ivp
  have ht : Tendsto c (𝓝 0) (𝓝 0) := by
    simpa only [hc] using ode.self_of_nhds.continuousAt.tendsto
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ Plane).comp
    (ContinuousLinearMap.fst ℝ (ℝ × Plane) Plane)
  have ht0 : ∀ᶠ t in 𝓝 0, HasDerivAt (fun u => ℓ (c u) - u) 0 t := by
    filter_upwards [ode] with t hd
    have hp : HasDerivAt (ℓ ∘ c) (1:ℝ) t := ℓ.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [sub_self,Function.comp_def] using hp.sub (hasDerivAt_id' t)
  have htime : ∀ᶠ t in 𝓝 0, (c t).1.1 = t := by
    filter_upwards [local_value ht0] with t he
    rw [hc,map_zero,sub_zero,sub_eq_zero] at he
    exact he
  have hl0 : ∀ᶠ t in 𝓝 0, HasDerivAt (L ∘ c) 0 t := by
    filter_upwards [ode,ht.eventually hInv] with t hd hh
    exact hh ▸ (hL.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hd
  have hlabel : ∀ᶠ t in 𝓝 0, L (c t) = 0 := by
    filter_upwards [local_value hl0] with t he
    simpa only [Function.comp_apply,hc,hL0] using he
  have hsmall : ∀ᶠ z : (ℝ × Plane) × Plane in 𝓝 0, |z.1.1| < 1/8 :=
    (isOpen_lt continuous_fst.fst.abs continuous_const).mem_nhds (by norm_num)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (inter_mem hInv hsmall))
  let D := ball (0 : (ℝ × Plane) × Plane) r
  have hcD : ∀ᶠ t in 𝓝 0, c t ∈ D := ht (ball_mem_nhds _ hr)
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : (ℝ × Plane) × Plane, z.1.1 = t →
      L z = 0 → z ∈ D ∧ (t ≠ 0 → z ∈ O0) := by
    filter_upwards [hcD,htime,hlabel,reg] with t hx h1 h2 h3
    intro z hz h0
    rw [hInj z (c t) (hz.trans h1.symm) (h0.trans h2.symm)]
    exact ⟨hx,h3⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  have hzero (z : (ℝ × Plane) × Plane) (hz : |z.1.1| ≤ δ) (hl : L z = 0) :
      z ∈ D ∧ (z.1.1 ≠ 0 → z ∈ O0) := by
    have hm : z.1.1 ∈ closedBall (0:ℝ) δ := by simpa [mem_closedBall,Real.norm_eq_abs] using hz
    exact hsub hm z rfl hl
  refine ⟨D,D ∩ O0,L,δ/2,δ,?_,fun z hz => (sub hz).1,inter_subset_right,
    1/8,by norm_num,fun z hz => le_of_lt (sub hz).2.2⟩
  refine ⟨isOpen_ball,?_,isOpen_ball.inter ho,inter_subset_left,mem_ball_self hr,hL0,
    by linarith,by linarith,fun _ _ => hL.contDiffAt,fun z hz => (sub hz).2.1,
    fun z _ hz hl => (hzero z hz hl).1,?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure
      closure_ball_subset_closedBall
  intro z _ hz hl hb
  have hn : z.1.1 ≠ 0 := by
    intro he
    rw [he,abs_zero] at hb
    linarith
  exact ⟨(hzero z hz hl).1,(hzero z hz hl).2 hn⟩

end
end OnePatch.Physical.Geometry.Contour
