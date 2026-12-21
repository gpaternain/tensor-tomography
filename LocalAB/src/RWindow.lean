import RTemperate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem temp_cut {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (L : X →L[ℝ] ℝ) : HasTemperateGrowth (fun x => f (L x)) := by
  have h : HasTemperateGrowth f := by
    refine ⟨hf,fun n => ?_⟩
    have hi := (hc.iteratedFDeriv n).isCompact_range (hf.continuous_iteratedFDeriv
      (m := n) (mod_cast le_top))
    obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨0,C,fun t => by simpa using hC _ (Set.mem_range_self t)⟩
  refine ⟨hf.comp L.contDiff,fun n => ?_⟩
  obtain ⟨k,C,hc',hg⟩ := h.norm_iteratedFDeriv_le_uniform_aux n
  obtain ⟨l,D,hd,hg'⟩ := L.hasTemperateGrowth.norm_iteratedFDeriv_le_uniform_aux n
  refine ⟨k+l*n,n.factorial * (C*(1+‖L‖)^k) * (D+1)^n,fun x => ?_⟩
  have H : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i L x‖ ≤ ((D+1)*(1+‖x‖)^l)^i := by
    intro i hi he
    apply (hg' i he x).trans
    rw [mul_pow]
    have hi' : i ≠ 0 := Nat.ne_of_gt hi
    gcongr
    · exact le_trans (by simp) (le_self_pow₀ (by simp [hd]) hi')
    · exact le_self_pow₀ (one_le_pow₀ (by simp)) hi'
  apply (norm_iteratedFDeriv_comp_le hf L.contDiff (mod_cast le_top) x
    (fun i hi => hg i hi (L x)) H).trans
  have hh : 1+‖L x‖ ≤ (1+‖L‖)*(1+‖x‖) := by
    nlinarith [norm_nonneg x,norm_nonneg L,L.le_opNorm x]
  calc
    _ ≤ (n.factorial : ℝ) * (C*((1+‖L‖)*(1+‖x‖))^k) *
        ((D+1)*(1+‖x‖)^l)^n := by gcongr
    _ = _ := by rw [pow_add,pow_mul,mul_pow,mul_pow]; ring

def collar : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
def timeFactor (t : ℝ) := collar t * Real.exp (t^2)

theorem timeFactor_nonneg (t : ℝ) : 0 ≤ timeFactor t :=
  mul_nonneg collar.nonneg (Real.exp_pos _).le

theorem timeFactor_eq {t : ℝ} (ht : |t| ≤ 1/4) : timeFactor t = Real.exp (t^2) := by
  unfold timeFactor
  rw [collar.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq,collar] using ht),
    one_mul]

theorem timeFactor_temp (L : X →L[ℝ] ℝ) : HasTemperateGrowth (fun x => timeFactor (L x)) :=
  temp_cut (collar.contDiff.mul ((contDiff_id.pow 2).exp)) collar.hasCompactSupport.mul_right L

end
end OnePatch.Angular.Calculus.Realization
