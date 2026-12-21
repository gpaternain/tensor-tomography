import Packets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Uniform global estimates for the difference between a quadratic tangent
and the original weight. All bounds hold with external parameters frozen. -/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


private theorem quad_bound {f : E → ℝ} {d : E → E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} {M : ℝ}
    (df : ∀ x, HasFDerivAt f (d x) x) (dd : ∀ x, HasFDerivAt d (H x) x)
    (hM : 0 ≤ M) (hb : ∀ x, ‖H x‖ ≤ M) (x y : E) :
    |f y - f x - d x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have hlip (z : E) : ‖d z - d x‖ ≤ M * ‖z - x‖ :=
    (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ => (dd t).hasFDerivWithinAt) (fun t _ => hb t) (mem_univ x) (mem_univ z)
  rw [← Real.norm_eq_abs, sq, ← mul_assoc]
  refine (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun t _ => (df t).hasFDerivWithinAt) (fun z hz => ?_)
    (Metric.mem_closedBall_self (norm_nonneg _)) ?_
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact (hlip z).trans (mul_le_mul_of_nonneg_left hz hM)
  · rw [Metric.mem_closedBall, dist_eq_norm]

private theorem shift_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {d : E → E →L[ℝ] G} (df : ∀ x, HasFDerivAt f (d x) x) (D x : E) :
    HasFDerivAt (fun t => f (t + D) - f t) (d (x + D) - d x) x := by
  exact ((df (x + D)).comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const D)).sub (df x)

/-- A common quadratic coefficient C with room for one extra Gaussian
in the estimate of translated differences. -/
structure SlopeCutoff (ψ : E → ℝ) (a : E → E) (C M L : ℝ) : Prop where
  df : ∀ x, HasFDerivAt ψ (innerSL ℝ (a x)) x
  hess : ∃ H : E → E →L[ℝ] E →L[ℝ] ℝ,
    (∀ x, HasFDerivAt (fun t => innerSL ℝ (a t)) (H x) x) ∧
    (∀ x, ‖H x‖ ≤ M) ∧ (∀ x y, ‖H x - H y‖ ≤ L * ‖x-y‖)
  nonpos : ∀ x, ψ x ≤ 0
  hM : 0 ≤ M
  hL : 0 ≤ L
  gap : M + 2 ≤ C

namespace SlopeCutoff
variable {ψ : E → ℝ} {a : E → E} {C M L : ℝ} (h : SlopeCutoff ψ a C M L)
include h

theorem pos : 0 < C := by linarith [h.hM, h.gap]

theorem continuous : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (h.df x).continuousAt

theorem continuous_grad : Continuous a := by
  obtain ⟨H,hd,_⟩ := h.hess
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨δ, hδ, ht⟩ := Metric.continuousAt_iff.mp (hd x).continuousAt ε he
  refine ⟨δ, hδ, fun {y} hy => ?_⟩
  have hu := ht hy
  simpa only [dist_eq_norm, ← map_sub, innerSL_apply_norm] using hu

theorem minorant (y x : E) :
    -(C + M) * ‖x-y‖ ^ 2 ≤ tangent C (ψ y) (a y) y x - ψ x ∧
    tangent C (ψ y) (a y) y x - ψ x ≤ -(2:ℝ) * ‖x-y‖ ^ 2 := by
  obtain ⟨H,hd,hb,_⟩ := h.hess
  have hu := abs_le.mp (quad_bound (d := fun y => innerSL ℝ (a y)) h.df hd h.hM hb y x)
  rw [innerSL_apply] at hu
  unfold tangent
  constructor
  · linarith [hu.2]
  · linarith [hu.1, mul_le_mul_of_nonneg_right h.gap (sq_nonneg ‖x-y‖)]

theorem tangent_nonpos (y x : E) : tangent C (ψ y) (a y) y x ≤ 0 := by
  linarith [(h.minorant y x).2, sq_nonneg ‖x-y‖, h.nonpos x]

/-- Apply the same second order estimate to a translated difference.
This gives the uniform Lipschitz bound without differentiating an integral. -/
theorem translated (y x D : E) :
    |(tangent C (ψ (y+D)) (a (y+D)) (y+D) (x+D) - ψ (x+D)) -
      (tangent C (ψ y) (a y) y x - ψ x)| ≤ L * ‖D‖ * ‖x-y‖ ^ 2 := by
  obtain ⟨H,hd,_,hb⟩ := h.hess
  have ht (t : E) : ‖H (t+D) - H t‖ ≤ L * ‖D‖ := by
    simpa only [add_sub_cancel_left] using hb (t+D) t
  have hu := quad_bound (shift_deriv (d := fun t => innerSL ℝ (a t)) h.df D)
    (shift_deriv hd D) (mul_nonneg h.hL (norm_nonneg _)) ht y x
  simp only [ContinuousLinearMap.sub_apply, innerSL_apply] at hu
  unfold tangent
  rw [add_sub_add_right_eq_sub]
  rw [← abs_neg] at hu
  convert hu using 2
  ring

end SlopeCutoff
end
end OnePatch.Packets
