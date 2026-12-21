import RChartJets

/-! Choose the scales after the coefficient bound and before the centre.
Both the displacement conditions and all cell size constraints hold
uniformly on the entire range of relevant frequencies. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 180000

variable {V ι : Type} [NormedAddCommGroup V] [Fintype ι]
    {a c M σ σ₀ q d J B₀ δ T r D : ℝ}

structure Fits (ι : Type) [Fintype ι] (M q σ σ₀ : ℝ) : Prop where
  pos : 0 < σ
  cap : σ ≤ σ₀
  one : σ ≤ 1
  small : q + σ ≤ 1
  shift : centreCost ι 12 M * σ ≤ 1/8
  disp : slopeCost ι M * σ ≤ 1/4

private theorem room (x t : ℝ) (ht : 0 < t) : ∃ b : ℝ, 0 < b ∧ ∀ σ ≤ b, 0 < σ → x * σ ≤ t := by
  refine ⟨t/(|x|+1),by positivity,?_⟩
  intro σ h hp
  have e := (le_div_iff₀ (by positivity : 0 < |x|+1)).mp h
  have hx := mul_le_mul_of_nonneg_right (le_abs_self x) hp.le
  linarith only [e,hx,hp]

theorem choose_scale (ι : Type) [Fintype ι] (M : ℝ) (hq : q ≤ 1/100)
    (hσ₀ : 0 < σ₀) : ∃ σ, Fits ι M q σ σ₀ := by
  obtain ⟨s,hs,hu⟩ := room (centreCost ι 12 M) (1/8) (by norm_num)
  obtain ⟨t,ht,hv⟩ := room (slopeCost ι M) (1/4) (by norm_num)
  let σ := min (min s t) (min σ₀ (1/2))
  have hp : 0 < σ := lt_min (lt_min hs ht) (lt_min hσ₀ (by norm_num))
  have le : σ ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨σ,hp,(min_le_right _ _).trans (min_le_left _ _),by linarith,by linarith,
    hu σ ((min_le_left _ _).trans (min_le_left _ _)) hp,
    hv σ ((min_le_left _ _).trans (min_le_right _ _)) hp⟩

theorem choose_depth (hr : 0 < r) (hσ : 0 < σ) :
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < a ∧ a ≤ 1/100 ∧
      2*a < (r/4)^2 ∧ 2*a < σ^2 := by
  have hs : 0 < min (1/100 : ℝ) (min ((r/4)^2/2) (σ^2/2)) := by positivity
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with a hp h
  obtain ⟨h₀,h₁⟩ := lt_min_iff.mp h
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  exact ⟨hp,h₀.le,by linarith only [h₂],by linarith only [h₃]⟩

theorem delta_small (hc : 0 < c) (hc' : c ≤ 1) (hq : q ≤ 1/100) (hD : 1 ≤ D) :
    q*c^2/D ≤ 1 := by
  have h₁ : c^2 ≤ 1 := by nlinarith
  rw [div_le_iff₀ (zero_lt_one.trans_le hD),one_mul]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith : q ≤ 1)).trans (h₁.trans hD)

open Recenter

theorem Fits.frame (fit : Fits ι M q σ σ₀)
    (hc : c ≤ 1/200) (hT : 8*T ≤ M) (p : Parameters c q (8*T) δ d B₀ J)
    (hδ : δ ≤ 1) {j : ℕ} {i : Index V a} (hl : L j i < 8*T*Recenter.R i) :
    let h := (Recenter.R i)⁻¹
    let A := h * L j i
    FrameSize ι c M σ q δ h A ∧ δ*A ≤ c := by
  intro h A
  have hr : 0 < Recenter.R i := by linarith only [R_ge i]
  have hh : 0 < h := inv_pos.mpr hr
  have ha : 0 < A := mul_pos hh (L_pos j i)
  have hm : A ≤ 8*T := by
    unfold A h
    rw [inv_mul_le_iff₀ hr,mul_comm (Recenter.R i)]
    exact hl.le
  have hw := mul_le_mul_of_nonneg_left hm p.delta.le
  exact ⟨⟨by linarith only [hc],p.delta.le,hδ,hh.le,
    inv_le_one_of_one_le₀ (by linarith only [R_ge i]),ha,hm.trans hT,p.qpos.le,
    fit.small,fit.shift,fit.disp⟩,by linarith only [hw,p.width,p.cpos]⟩

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
