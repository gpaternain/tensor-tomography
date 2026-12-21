import TraceSignals

/-! Passing from a uniform exponential bound on the fixed complex domain
to the integrated cap on all horizontal lines, with an arbitrarily small
increase of exponential rate. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes CoreNorm Set Filter MeasureTheory Metric
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V]
    {ι : Type*} [Fintype ι]

private theorem rate_gap {C D d B : ℝ} (m : ℝ) (hB : 0 < B) (hD : D < d) :
    ∀ᶠ r : ℝ in atTop,
      (C * Real.exp (D*r))^2 * m ≤ (B * Real.exp (d/r⁻¹))^2 := by
  have hp : 0 < 2*(d-D) := by linarith
  filter_upwards [eventually_ge_atTop ((C^2*m/B^2) / (2*(d-D)))] with r hr
  have he : C^2*m/B^2 ≤ Real.exp (2*(d-D)*r) := by
    have h := (div_le_iff₀ hp).mp hr
    linarith only [h,Real.add_one_le_exp (2*(d-D)*r)]
  have hu := (div_le_iff₀ (sq_pos_of_pos hB)).mp he
  rw [div_inv_eq_mul,mul_pow,mul_pow]
  calc
    _ = (C^2*m) * (Real.exp (D*r))^2 := by ring
    _ ≤ (Real.exp (2*(d-D)*r) * B^2) * (Real.exp (D*r))^2 :=
      mul_le_mul_of_nonneg_right hu (sq_nonneg _)
    _ = _ := by
      rw [mul_comm _ (B^2),mul_assoc, sq (Real.exp _), ← Real.exp_add, ← Real.exp_add,
        sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring

theorem cap_growth {c C D d B : ℝ} (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (hc : 0 < c) (hB : 0 < B) (hD : D < d) :
    ∀ᶠ r : ℝ in atTop, ∀ F : Phase V → Data ι,
      (∀ p ∈ omega V c c 7, ‖F p‖ ≤ C * Real.exp (D*r)) →
      ∃ M : ℝ, M^2 * μ.real (closedQ V (3*c)) ≤ (B*Real.exp (d/r⁻¹))^2 ∧
        ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
          ∀ x ∈ closedQ V (3*c), ‖BoxMass.line F u z x‖ ≤ M := by
  filter_upwards [rate_gap (C := C) (μ.real (closedQ V (3*c))) hB hD] with r hr
  intro F hF
  refine ⟨C * Real.exp (D*r), hr, ?_⟩
  intro u hu z hz x hx
  have hz' : z ∈ ball (0:ℂ) (2*c) := closedBall_subset_ball (by linarith) hz
  exact hF _ (fixed_line hc hu hz' hx)

end
end OnePatch.Physical.Geometry.Contour
