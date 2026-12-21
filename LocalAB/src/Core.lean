import Strip
import Collars

/-! Lower bound on a core under imaginary translations by the same
disc estimate used for derivatives. -/
namespace OnePatch.Core
open Set Metric Real MeasureTheory Filter
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {f : ℂ → H} {R C B M h α : ℝ}

theorem persistence (hh : 0 < h) (hB : 0 < B) (hM : 0 ≤ M)
    (hα : α ≤ 1/2) (hαB : 8 * B * α ≤ 1)
    (hd : DifferentiableOn ℂ f (closedBall 0 h))
    (hb : ∀ z ∈ closedBall (0:ℂ) h, ‖f z‖ ≤ B * M)
    (core : M/2 ≤ ‖f 0‖) {z : ℂ} (hz : ‖z‖ ≤ α * h) :
    M/4 ≤ ‖f z‖ := by
  have hpos := half_pos hh
  have hw (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (h/2)) :
      closedBall y (h/2) ⊆ closedBall (0:ℂ) h := by
    intro t ht
    rw [mem_closedBall] at hy ht ⊢
    linarith [dist_triangle t y 0]
  have diff (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (h/2)) :=
    (hd.diffContOnCl_ball (hw y hy)).differentiableAt isOpen_ball (mem_ball_self hpos)
  have bound (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (h/2)) :
      ‖deriv f y‖ ≤ (B*M)/(h/2) :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hpos (hd.diffContOnCl_ball (hw y hy))
      fun t ht => hb t (hw y hy (sphere_subset_closedBall ht))
  have hz' : z ∈ closedBall (0:ℂ) (h/2) := by
    rw [mem_closedBall,dist_zero_right]
    linarith [mul_le_mul_of_nonneg_right hα hh.le]
  have hv := (convex_closedBall (0:ℂ) (h/2)).norm_image_sub_le_of_norm_deriv_le
    diff bound (mem_closedBall_self hpos.le) hz'
  rw [sub_zero] at hv
  have hk : ‖f z - f 0‖ ≤ M/4 := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans ?_)
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    nlinarith only [mul_le_mul_of_nonneg_right hαB (mul_nonneg hM hh.le)]
  linarith [norm_sub_norm_le (f 0) (f z), norm_sub_rev (f 0) (f z)]

/-- α depends on the width, coarse rate and real comparison constant. -/
theorem radius (hR : 0 < R) (hC : 0 ≤ C) (hB : 0 < B) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/2 ∧ ∀ {h M : ℝ}, 0 < h → h ≤ R → 0 ≤ M →
      ∀ f : ℂ → H, DifferentiableOn ℂ f (closedBall 0 R) →
      (∀ z ∈ closedBall (0:ℂ) R, z.im = 0 → ‖f z‖ ≤ B*M) →
      (∀ z ∈ closedBall (0:ℂ) R, ‖f z‖ ≤ B*M*exp (C/h)) →
      M/2 ≤ ‖f 0‖ → ∀ z : ℂ, ‖z‖ ≤ α*h → M/4 ≤ ‖f z‖ := by
  let D := B * exp (3*C/R)
  have hD : 0 < D := by unfold D; positivity
  let a := min (1/2:ℝ) (1/(8*D))
  have h₁ : a ≤ 1/2 := min_le_left _ _
  have h₂ : 8 * D * a ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨a, by unfold a; positivity, h₁, ?_⟩
  intro h M hh hs hm F hd diam big h₀ z hz
  have hsub : closedBall (0:ℂ) h ⊆ closedBall 0 R := closedBall_subset_closedBall hs
  refine persistence hh hD hm h₁ h₂ (hd.mono hsub) ?_ h₀ hz
  intro w hw
  apply (Strip.propagation hR hh hC (mul_nonneg hB.le hm) hd diam big (hsub hw)).trans
  unfold D
  rw [mul_right_comm B (exp _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  apply mul_le_of_le_one_right (by positivity)
  rw [div_le_one hh]
  simpa only [mem_closedBall,dist_zero_right] using hw

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]

/-- A ball whose radius is proportional to h has fixed, positive
mass in the rescaled measure. -/
theorem integrate (hh : 0 < h) (ha : 0 < α) (g : V → ℝ)
    (hi : Integrable g μ) (hn : ∀ β, 0 ≤ g β)
    (hb : ∀ β, ‖β‖ ≤ α*h → M^2 ≤ g β) :
    μ.real (closedBall 0 1) * α^Module.finrank ℝ V * M^2 ≤
      (∫ β, g β ∂μ) / h^Module.finrank ℝ V := by
  let S := closedBall (0:V) (α*h)
  have h₁ : (∫ _ in S, M^2 ∂μ) ≤ ∫ β in S, g β ∂μ := by
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_closedBall_lt_top))
      hi.integrableOn measurableSet_closedBall ?_
    intro β hβ
    exact hb β (by simpa only [S,mem_closedBall,dist_zero_right] using hβ)
  have he := h₁.trans (setIntegral_le_integral hi (Eventually.of_forall hn))
  rw [setIntegral_const,smul_eq_mul] at he
  unfold S at he
  rw [Measure.addHaar_real_closedBall' μ _ (by positivity),mul_pow] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) he

end
end OnePatch.Core
