import SiteWindow
import ShellWindows

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Topology Metric Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {a δ c T H : ℝ} {s : Signals V}
    {U : Site V → ℝ →ᵇ ℂ}
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (m : Measure (Site V)) [m.IsAddHaarMeasure]

theorem shell_cover (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (g : CoreGrowth s a c H T) (hv : Dominates s a c T U)
    (ha : 0 < a) (hc : 0 < c) (δ : ℝ) :
    Cover μ s a c δ (mass m (region V a c) T U) := by
  have h : 0 < c/100 := by positivity
  have ho : m (region V a c) < ⊤ := (base_patch m ha h).1
  obtain ⟨d,hd⟩ := realize ht U hU.continuous hs
  have he : baseNorm m (region V a c) d = mass m (region V a c) T U := by
    funext η
    simp only [mass,baseNorm,hd]
  have cont := baseNorm_cont m d ht ho
  rw [he] at cont
  obtain ⟨D,hD,hw⟩ := center_window μ m ht hU hs g hv ha hc δ cont
  obtain ⟨n,u,hu,hv'⟩ := windows h
  refine ⟨2,n,4/a^4,2*D,by positivity,by positivity,?_⟩
  intro l hl r
  have hr : 4 ≤ r := by
    exact (show (4:ℝ) = 2^2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
  have hr' : 0 < r := by linarith only [hr]
  have hru (i : Fin n) : 4 ≤ r*u i := hr.trans (le_mul_of_one_le_right hr'.le (hu i).1)
  refine ⟨fun i => originBox V ha (hru i),fun i => origin_control V ha (hru i) (hu i),?_⟩
  apply (split_shell h hr' hu hv' (cont.norm.pow 2) (fun _ => sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => hw (r*u i) (hru i))) (by positivity : 0 ≤ 2*r)).trans_eq
  rw [← Finset.mul_sum]
  ring

end
end OnePatch.Physical.Geometry.Contour
