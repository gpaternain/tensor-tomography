import RChartCR
import ExteriorUnique

/-! The rescaled contour operator only needs to be tested on the real
slice. A single complex line through each target is enough. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 190000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Phase V)} {f : Phase V → ℂ} {c : ℝ}

theorem unique_disc {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 2))
    (he : ∀ t : ℝ, |t| < 2 → g t = 0) : g Complex.I = 0 := by
  have hc : IsPreconnected (ball (0:ℂ) 2) := (convex_ball _ _).isPreconnected
  have hd : Tendsto Complex.ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < y from hy))
  have heq : ∃ᶠ w in 𝓝[≠] (0:ℂ), g w = 0 := by
    apply hd.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 2 by norm_num))] with y hy hy'
    exact he y ((abs_of_pos (show 0 < y from hy)).trans_lt hy')
  have ha := hg.analyticOnNhd isOpen_ball
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => (0:ℂ)) (ball 0 2) := fun _ _ => analyticAt_const
  exact ha.eqOn_of_preconnected_of_frequently_eq hb hc (mem_ball_self (by norm_num)) heq
    (show Complex.I ∈ ball (0:ℂ) 2 by simp)

theorem CR.line (hf : CR D f) (u : V) (p : Phase V) {z : ℂ}
    (hz : verticalShift u z p ∈ D) :
    DifferentiableAt ℂ (fun w => f (verticalShift u w p)) z := by
  have hd := (vertical_complex (u := u)
    (hf.smooth.differentiable (by simp) (verticalShift u z p))).mpr (hf.cr _ hz u)
  have he : (fun w => f (verticalShift u w p)) =
      (fun w => f (verticalShift u w (verticalShift u z p))) ∘ (fun w => w - z) := by
    funext w
    simp [verticalShift,shift,sub_smul,add_assoc]
  rw [he]
  apply DifferentiableAt.comp z _ (differentiableAt_id.sub_const z)
  simpa using hd

theorem CR.unique (hf : CR (omega V c c 8) f)
    (he : ∀ x ∈ Q V (8*c), f (x,0) = 0) {x : Phase V}
    (hx : x ∈ omega V c c 2) : f x = 0 := by
  have h₁ := mem_ball.mp hx.1
  have h₂ := mem_ball_zero_iff.mp hx.2
  have hc : 0 < c := by linarith [norm_nonneg x.2]
  let g := fun z => f (verticalShift x.2 z (x.1,0))
  have hin (z : ℂ) (hz : z ∈ ball (0:ℂ) 2) :
      verticalShift x.2 z (x.1,0) ∈ omega V c c 8 := by
    have hd := mem_ball_zero_iff.mp hz
    have hu (w : ℝ) (hw : |w| ≤ ‖z‖) : ‖w • x.2‖ < 4*c := by
      rw [norm_smul,Real.norm_eq_abs]
      nlinarith only [hw,hd,h₂,mul_le_mul_of_nonneg_right (hw.trans hd.le) (norm_nonneg x.2)]
    refine ⟨mem_ball.mpr ?_,mem_ball_zero_iff.mpr ?_⟩
    · let v := shift 0 (z.re • x.2)
      have h' : ‖v‖ < 4*c := by
        unfold v
        rw [norm_shift,abs_zero,max_lt_iff]
        exact ⟨hu _ (Complex.abs_re_le_norm _),by positivity⟩
      change dist (x.1 + v) (centre V) < 8*c
      have hd' := dist_triangle (x.1+v) x.1 (centre V)
      rw [add_comm x.1 v,dist_add_self_left] at hd'
      rw [add_comm x.1 v]
      linarith
    · change ‖(0:V) + z.im • x.2‖ < 8*c
      rw [zero_add]
      linarith only [hu _ (Complex.abs_im_le_norm _),hc]
  have hg : DifferentiableOn ℂ g (ball 0 2) :=
    fun z hz => (hf.line _ _ (hin z hz)).differentiableWithinAt
  have h : g Complex.I = 0 := by
    apply unique_disc hg
    intro t ht
    have h := hin (t : ℂ) (by simpa [Real.norm_eq_abs] using ht)
    have he' := he _ h.1
    simpa only [g,verticalShift,Complex.ofReal_im,zero_smul,zero_add] using he'
  simpa [g,verticalShift,shift] using h

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
