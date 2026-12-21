import SGBoxFactor
import SGInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A parametrized quadratic normal form for a smooth function in one
time variable. The inverse of the signed square root is smooth, and the
strict ordering identifies the earlier and later roots. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6400

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {D B : ℝ × A → ℝ} {p : A}

private theorem order_near (hd : ContDiff ℝ ∞ D) (hn : 0 < normal D (0,p)) :
    ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ),p), z.1 < z.2.1 →
      D (z.1,z.2.2) < D (z.2.1,z.2.2) := by
  have ht : ∀ᶠ z in 𝓝 ((0:ℝ),p), 0 < normal D z :=
    (normal_smooth hd).continuous.continuousAt.tendsto.eventually_const_lt hn
  rw [nhds_prod_eq,eventually_prod_iff] at ht
  obtain ⟨a,ha,b,hb,h⟩ := ht
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ha
  filter_upwards [continuousAt_fst.tendsto.eventually (eventually_mem_set.mpr
      (ball_mem_nhds (0:ℝ) hε)),
      continuousAt_snd.fst.tendsto.eventually (eventually_mem_set.mpr
        (ball_mem_nhds (0:ℝ) hε)),continuousAt_snd.snd.tendsto.eventually hb]
      with z h₁ h₂ h₃
  have hm : StrictMonoOn (fun t => D (t,z.2.2)) (ball 0 ε) := by
    refine strictMonoOn_of_deriv_pos (convex_ball _ _)
      (hd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn ?_
    intro t ht
    rw [(deriv_normal hd t z.2.2).deriv]
    exact h (he (interior_subset ht)) h₃
  exact hm h₁ h₂

private theorem ordered_roots {a b r : ℝ} (h : a < b) (ha : a^2 = r) (hb : b^2 = r) :
    0 ≤ r ∧ -Real.sqrt r = a ∧ Real.sqrt r = b := by
  have e : a + b = 0 := (mul_eq_zero.mp (show (a-b)*(a+b) = 0 by
    nlinarith only [ha,hb])).resolve_left (sub_ne_zero.mpr h.ne)
  have hp : 0 ≤ b := by linarith
  rw [← hb,Real.sqrt_sq hp]
  exact ⟨sq_nonneg _,by linarith,rfl⟩

variable [FiniteDimensional ℝ A]

theorem morse_chart (hs : ContDiff ℝ ∞ B) (hz : B (0,p) = 0)
    (hn : normal B (0,p) = 0) (hpos : 0 < normal (normal B) (0,p)) :
    ∃ (r : A → ℝ) (D : ℝ × A → ℝ), r p = 0 ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ D ∧
      0 < normal D (0,p) ∧ ∀ᶠ z in 𝓝 ((0:ℝ),p), B z = 0 → D z ^ 2 = r z.2 := by
  obtain ⟨α,hα,hleft,hright⟩ := scalar_inverse_both
    (Eventually.of_forall fun _ => (normal_smooth hs).contDiffAt) hpos.ne'
  let c := fun x => α (0,x)
  have hc : ContDiff ℝ ∞ c := hα.comp (contDiff_const.prodMk contDiff_id)
  have h0 : c p = 0 := by
    have he := hleft.self_of_nhds
    rw [hn] at he
    exact he
  have hc₀ : ∀ᶠ x in 𝓝 p, normal B (c x,x) = 0 := by
    rw [hn] at hright
    exact (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hright
  let F := fun z : ℝ × A => B (z.1 + c z.2,z.2)
  have hf : ContDiff ℝ ∞ F :=
    hs.comp ((contDiff_fst.add (hc.comp contDiff_snd)).prodMk contDiff_snd)
  have hnf : normal F = fun z : ℝ × A => normal B (z.1 + c z.2,z.2) :=
    funext (shift_normal hs hc)
  have hpos' : 0 < normal (normal F) (0,p) := by
    rw [hnf,shift_normal (normal_smooth hs) hc]
    simpa only [h0,add_zero] using hpos
  obtain ⟨R,hR,hR₀,hR'⟩ := quadratic_factor hf hpos'
  let j := fun z : ℝ × A => (z.1 - c z.2,z.2)
  have hj : ContDiff ℝ ∞ j :=
    (contDiff_fst.sub (hc.comp contDiff_snd)).prodMk contDiff_snd
  have hj₀ : j (0,p) = (0,p) := by simp [j,h0]
  have hr : ∀ᶠ z in 𝓝 ((0:ℝ),p), 0 < R (j z) :=
    (hR.comp hj).continuous.continuousAt.tendsto.eventually_const_lt
      (show 0 < R (j (0,p)) by rw [hj₀]; exact hR₀)
  obtain ⟨S,hS,hsq⟩ := smooth_germ
    (f := fun z => Real.sqrt (R (j z)))
    (hr.mono fun _ h => (hR.comp hj).contDiffAt.sqrt h.ne')
  let D := fun z : ℝ × A => (z.1 - c z.2) * S z
  have hd : ContDiff ℝ ∞ D := (contDiff_fst.sub (hc.comp contDiff_snd)).mul hS
  have hD : 0 < normal D (0,p) := by
    have d := (((hasDerivAt_id' (0:ℝ)).sub_const (c p)).mul (deriv_normal hS 0 p)).unique
      (deriv_normal hd 0 p)
    rw [h0,sub_zero,zero_mul,add_zero,one_mul,← hsq.self_of_nhds] at d
    change Real.sqrt (R (j (0,p))) = normal D (0,p) at d
    rw [← d,hj₀]
    exact Real.sqrt_pos_of_pos hR₀
  refine ⟨fun x => -B (c x,x),D,by simp [h0,hz],(hs.comp (hc.prodMk contDiff_id)).neg,
    hd,hD,?_⟩
  filter_upwards [hr,hsq,continuousAt_snd.tendsto.eventually hc₀] with z hr' he hc'
  intro hB
  have hnf₀ : normal F (0,z.2) = 0 := by
    rw [hnf]
    simpa only [zero_add] using hc'
  have h := hR' (z.1 - c z.2) z.2 hnf₀
  simp only [F,sub_add_cancel,zero_add,hB] at h
  change ((z.1 - c z.2) * S z)^2 = -B (c z.2,z.2)
  change Real.sqrt (R (j z)) = S z at he
  rw [← he,mul_pow,Real.sq_sqrt hr'.le]
  exact eq_neg_of_add_eq_zero_right h.symm

theorem morse_times (hs : ContDiff ℝ ∞ B) (hz : B (0,p) = 0)
    (hn : normal B (0,p) = 0) (hpos : 0 < normal (normal B) (0,p)) :
    ∃ (r : A → ℝ) (θ : ℝ × A → ℝ), r p = 0 ∧ ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ θ ∧
      ∀ᶠ z in 𝓝 ((0:ℝ),(0:ℝ),p), z.1 < z.2.1 → B (z.1,z.2.2) = 0 →
        B (z.2.1,z.2.2) = 0 → 0 ≤ r z.2.2 ∧
          θ (-Real.sqrt (r z.2.2),z.2.2) = z.1 ∧ θ (Real.sqrt (r z.2.2),z.2.2) = z.2.1 := by
  obtain ⟨r,D,h₀,hr,hd,hpos',hD⟩ := morse_chart hs hz hn hpos
  obtain ⟨θ,hθ,hθ'⟩ := scalar_inverse (Eventually.of_forall fun _ => hd.contDiffAt) hpos'.ne'
  refine ⟨r,θ,h₀,hr,hθ,?_⟩
  have hu := hD.and hθ'
  filter_upwards [order_near hd hpos',
    (continuousAt_fst.tendsto.prodMk_nhds continuousAt_snd.snd.tendsto).eventually hu,
    continuousAt_snd.tendsto.eventually hu] with z hm ha hb
  intro h h₁ h₂
  obtain ⟨hr',he,hf⟩ := ordered_roots (hm h) (ha.1 h₁) (hb.1 h₂)
  rw [he,hf]
  exact ⟨hr',ha.2,hb.2⟩

end
end OnePatch.Physical.Geometry.Contour.Glancing
