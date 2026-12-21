import CentreMass

/-! Uniform exponential growth on all scaled real cores follows from
the bounded range of a compactly supported continuous contour trace. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Set Boxes Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1500000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem trace_growth {T c a : ℝ} {U : Space V × V → ℝ →ᵇ ℂ} (ht : 0 < T)
    (hc : c ≤ 1/20000000) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U) :
    ∃ H : ℝ, ∀ i : Index V a, ∀ x ∈ Q V (c/100),
      density T U (place a i.val x) ≤ H * Real.exp (4*T*R i) := by
  obtain ⟨M,hM⟩ := (hs.isCompact_range hU.continuous).exists_bound_of_continuousOn
    continuous_id.continuousOn
  refine ⟨(T*M)^2,?_⟩
  intro i x hx
  let w := place a i.val x
  have hr : 0 ≤ R i := (by norm_num : (0:ℝ) ≤ 4).trans (R_ge i)
  have hf : |w.2.2.2.2| ≤ 2 * R i := by
    have hu := abs_lt.mp ((mem_Q x _).mp hx).2.2.2.2
    have hv : |x.2.2.2.2| ≤ 2 := abs_le.mpr (by constructor <;> linarith only [hu,hc])
    change |R i * x.2.2.2.2| ≤ _
    rw [abs_mul,abs_of_nonneg hr,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hv hr
  have he : Real.exp (T * |w.2.2.2.2|) ≤ Real.exp (2*T*R i) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hf ht.le]
  have hm : ‖U (spatial w)‖ ≤ M := hM (U (spatial w)) (mem_range_self _)
  have hb := (integral_bound ht (U (spatial w)) w.2.2.2.2).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul he hm (norm_nonneg _) (Real.exp_pos _).le) ht.le)
  apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq
  rw [show 4*T*R i = 2*T*R i + 2*T*R i by ring, Real.exp_add]
  ring

omit [NormedSpace ℝ V] [NormedAddCommGroup V] in
theorem trace_zero {T : ℝ} {U : Space V × V → ℝ →ᵇ ℂ} (ht : 0 < T)
    (hz : ∀ x : Space V × V, x.1.1 < 0 → U x = 0) (w : Coord V) (hw : w.1 < 0) :
    density T U w = 0 := by
  rw [density, hz (spatial w) hw, ← transform_apply ht, map_zero, norm_zero]
  norm_num

end
end OnePatch.Physical.Geometry.Contour
