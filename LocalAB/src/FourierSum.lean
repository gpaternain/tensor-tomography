import WeightedConvolution

/-! Adding the constant part of a multiplier. -/
namespace OnePatch.Angular
open MeasureTheory Filter
noncomputable section

variable {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem multiplier_sum {f g : E → H} (c : ℂ)
    (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hj : Integrable (fun x => ‖g x‖ ^ 2) μ)
    {A B : ℝ} (hc : ‖c‖ ≤ A)
    (hb : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ B ^ 2 * ∫ x, ‖f x‖ ^ 2 ∂μ) :
    Integrable (fun x => ‖c • f x + g x‖ ^ 2) μ ∧
    (∫ x, ‖c • f x + g x‖ ^ 2 ∂μ) ≤
      2 * (A ^ 2 + B ^ 2) * ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hm : StronglyMeasurable (fun x => ‖c • f x + g x‖ ^ 2) :=
    ((hf.const_smul c).add hg).norm.pow 2
  have hd (x : E) : ‖c • f x + g x‖ ^ 2 ≤ 2 * (A ^ 2 * ‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
    have h := norm_add_le (c • f x) (g x)
    rw [norm_smul] at h
    have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (le_refl ‖g x‖))
    apply (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans
    nlinarith [sq_nonneg (A * ‖f x‖ - ‖g x‖)]
  have hx := ((hi.const_mul (A ^ 2)).add hj).const_mul 2
  have hy : Integrable (fun x => ‖c • f x + g x‖ ^ 2) μ := by
    refine hx.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hd x
  refine ⟨hy, (integral_mono hy hx hd).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hi.const_mul _) hj, integral_const_mul]
  rw [mul_assoc 2 (A^2 + B^2), add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) zero_le_two

end
end OnePatch.Angular
