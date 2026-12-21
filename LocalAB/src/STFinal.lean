import FlowEvolution
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Recover the jointly smooth evolution map from solutions on a fixed
time interval. Uniqueness identifies all shorter intervals with rescalings
of a single path, including when the two endpoints coincide. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Set Topology
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem compare_paths {G : ℝ × Y → Y} {K : ℝ≥0} (hl : LipschitzWith K G)
    (θ : ℝ → ℝ → Y → ℝ → Y)
    (h0 : ∀ s t y, θ s t y 0 = y)
    (hd : ∀ s t y u, u ∈ Ioo (-2:ℝ) 2 → HasDerivAt (θ s t y)
      ((t-s) • G (s + (t-s)*u, θ s t y u)) u)
    (s t T : ℝ) (y : Y) (h : |t-s| < T-s) :
    θ s t y 1 = θ s T y ((t-s)/(T-s)) := by
  let r := (t-s)/(T-s)
  have hT : 0 < T-s := lt_of_le_of_lt (abs_nonneg _) h
  have hr : |r| < 1 := by
    unfold r
    rw [abs_div,abs_of_pos hT,div_lt_iff₀ hT,one_mul]
    exact h
  have hmul : r * (T-s) = t-s := div_mul_cancel₀ _ hT.ne'
  let v := fun (u : ℝ) (x : Y) => (t-s) • G (s + (t-s)*u,x)
  have hv : ∀ u ∈ Ioo (-2:ℝ) 2, LipschitzOnWith (‖t-s‖₊ * K) (v u) univ := by
    intro u _
    refine LipschitzOnWith.of_dist_le_mul fun x _ z _ => ?_
    unfold v
    rw [dist_smul₀,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [Prod.dist_eq,max_eq_right (dist_nonneg (x := x) (y := z))] using
      hl.dist_le_mul (s + (t-s)*u,x) (s + (t-s)*u,z)
  let g := fun u => θ s T y (r*u)
  have hg : ∀ u ∈ Ioo (-2:ℝ) 2, HasDerivAt g (v u (g u)) u := by
    intro u hu
    have hu' : r*u ∈ Ioo (-2:ℝ) 2 := by
      rw [mem_Ioo,← abs_lt,abs_mul]
      exact (mul_le_mul_of_nonneg_right hr.le (abs_nonneg u)).trans_lt
        (by rw [one_mul]; exact abs_lt.mpr hu)
    have dr : HasDerivAt (fun x => r*x) r u := by
      simpa using (hasDerivAt_id' u).const_mul r
    have dh := (hd s T y (r*u) hu').scomp u dr
    rw [smul_smul,hmul,← mul_assoc (T-s),mul_comm (T-s),hmul] at dh
    exact dh
  have eq : θ s t y 0 = g 0 := by simp [g,h0]
  have e := ODE_solution_unique_of_mem_Ioo hv (t₀ := 0) (by norm_num)
    (f := θ s t y) (g := g)
    (fun u hu => ⟨hd s t y u hu,mem_univ _⟩) (fun u hu => ⟨hg u hu,mem_univ _⟩) eq
  simpa only [g,mul_one] using e (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num)

/-- The derivative in the final time follows by comparing with a longer
path. Only evaluation at a fixed time is used to prove joint smoothness. -/
theorem smooth_ivp_of_smooth_path (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y]
    (H : ∀ G : ℝ × Y → Y, ContDiff ℝ ∞ G → HasCompactSupport G →
      ∃ ψ : ℝ × ℝ × Y → C(Icc (-2:ℝ) 2,Y), ContDiff ℝ ∞ ψ ∧
      (∀ s t y, ψ (s,t,y) (projIcc (-2:ℝ) 2 (by norm_num) 0) = y) ∧
      (∀ s t y (u:ℝ), u ∈ Ioo (-2:ℝ) 2 →
        HasDerivAt (fun r => ψ (s,t,y) (projIcc (-2:ℝ) 2 (by norm_num) r))
          ((t-s) • G (s+(t-s)*u,ψ (s,t,y) (projIcc (-2:ℝ) 2 (by norm_num) u))) u)) :
    SmoothIVP Y := by
  intro G hs hk
  obtain ⟨ψ,hψ,h0,hd⟩ := H G hs hk
  let π := projIcc (-2:ℝ) 2 (by norm_num)
  let θ := fun s t y u => ψ (s,t,y) (π u)
  let Φ := fun z => ψ z (π 1)
  have hΦ : ContDiff ℝ ∞ Φ :=
    (ContinuousMap.evalCLM ℝ (π 1) (M := Y)).contDiff.comp hψ
  have d := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := d.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  have hl : LipschitzWith C.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le d.1 fun p =>
      show ‖fderiv ℝ G p‖ ≤ (C.toNNReal:ℝ) from (hC p).trans (Real.le_coe_toNNReal _)
  have e (s t T : ℝ) (y : Y) (h : |t-s| < T-s) :
      Φ (s,t,y) = θ s T y ((t-s)/(T-s)) := compare_paths hl θ h0 hd s t T y h
  refine ⟨Φ,hΦ,?_,?_⟩
  · intro s y
    rw [e s s (s+1) y (by simp),sub_self,zero_div]
    exact h0 s (s+1) y
  intro s y t
  let T := s + (|t-s| + 1)
  have ht : |t-s| < T-s := by simp [T]
  have hT : 0 < T-s := (abs_nonneg _).trans_lt ht
  let r := fun x => (x-s)/(T-s)
  have hr : r t ∈ Ioo (-2:ℝ) 2 := by
    change (t-s)/(T-s) ∈ Ioo (-2:ℝ) 2
    rw [mem_Ioo,← abs_lt,abs_div,abs_of_pos hT,div_lt_iff₀ hT]
    linarith
  have dr : HasDerivAt r (T-s)⁻¹ t := by
    simpa [r] using ((hasDerivAt_id' t).sub_const s).div_const (T-s)
  have he : (fun x => Φ (s,x,y)) =ᶠ[𝓝 t] θ s T y ∘ r := by
    have hlt : ∀ᶠ x in 𝓝 t, |x-s| < T-s :=
      (continuousAt_id.sub continuousAt_const).abs.eventually (gt_mem_nhds ht)
    exact hlt.mono fun x hx => e s x T y hx
  have htime : s + (T-s)*r t = t := by
    unfold r
    rw [mul_div_cancel₀ _ hT.ne',add_sub_cancel]
  have dh := (hd s T y (r t) hr).scomp t dr
  rw [inv_smul_smul₀ hT.ne',htime] at dh
  rw [e s t T y ht]
  exact dh.congr_of_eventuallyEq he

end
end OnePatch.Physical.Geometry.Contour
