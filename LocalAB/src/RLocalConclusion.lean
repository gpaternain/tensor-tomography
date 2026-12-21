import RLocalSeparator
import RLocalFixed

/-! The same first-order separator used in the inverse problem suffices to
bound the off-support piece in the direct problem. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 610000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

variable {w} {U : (Family E Ψ)ˣ} {u : Test E} {K C c : ℝ}

theorem Separator.local_polynomial (hw : Separator U w)
    (f : Test E) (h : LaplacianBounds w u K C) (hA : 2*C ≤ w.A^2) (hc : 24 ≤ c*w.A)
    {P : ℝ} (hp₀ : 0 ≤ P)
    (hu : ‖action w ((baseB E Ψ)^8) u‖ ≤ P * (w.N:ℝ)^16)
    (R : Test E → ℝ) (hR : ∀ x y, R (x+y) ≤ R x + R y)
    (hn : ∀ y, R y ≤ ‖y‖)
    (hr : ∀ y, Real.exp (c*s w) * R y ≤ ‖action w (U.val : Family E Ψ) y‖)
    (hv : action w (U.val : Family E Ψ) (action w ((baseB E Ψ)^8) (f-u)) =
        action w ((baseB E Ψ)^8) (f-u)) :
    R (action w (filterOp E Ψ) f) ≤
      (K * localPrice w.A + (‖times (profile_temp w.A) f‖ + P) *
        ((2:ℝ)^16 * (Nat.factorial 16 : ℝ))) * (1/4)^w.N := by
  let F := ‖times (profile_temp w.A) f‖ + P
  have hf : 0 ≤ F := by unfold F; positivity
  have ht := (hr _).trans (hw.filter_contract (f-u))
  rw [hv] at ht
  have hb : R (action w (filterOp E Ψ) (f-u)) ≤
      Real.exp (-(c*s w)) * (F * (w.N:ℝ)^16) := by
    rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
    exact ht.trans (fixed_complement w u f hu)
  have hp : (w.N:ℝ)^16 ≤ 3^w.N * (w.N:ℝ)^16 :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have hq := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp hf) (Real.exp_pos _).le)
  rw [mul_left_comm] at hq
  have he := hq.trans (mul_le_mul_of_nonneg_left (local_far_absorb w 16 hc) hf)
  have hw' := (hR (action w (filterOp E Ψ) u) (action w (filterOp E Ψ) (f-u))).trans
    (add_le_add ((hn _).trans (h.filter_local hA)) he)
  rw [← map_add,add_sub_cancel] at hw'
  rw [add_mul,mul_assoc F]
  exact hw'

end
end OnePatch.Angular.Calculus.Realization
