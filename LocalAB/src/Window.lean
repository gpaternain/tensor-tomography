import TimeTest
import TestDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Dilations of one smooth compactly supported function give frequency
windows. Each window is locally constant on a growing interval, while
every fixed derivative order has a bound independent of the dilation. -/
namespace OnePatch.Physical.Geometry.Frequency
open Filter Set
open scoped ContDiff Topology
noncomputable section

private def cutoff : ℝ → ℂ := (compact_cutoff (T := 1) one_pos).choose

private theorem cutoff_spec : Transport.Test Set.univ cutoff ∧
    ∀ t, |t| < 2*1 → cutoff t = 1 :=
  (compact_cutoff (T := 1) one_pos).choose_spec

def window (n : ℕ) (η : ℝ) := cutoff (((n:ℝ)+1)⁻¹ * η)

theorem window_smooth (n : ℕ) : ContDiff ℝ ∞ (window n) :=
  cutoff_spec.1.1.comp (contDiff_const.mul contDiff_id)

theorem window_compact (n : ℕ) : HasCompactSupport (window n) :=
  cutoff_spec.1.compact.comp_homeomorph
    (Homeomorph.mulLeft₀ (((n:ℝ)+1)⁻¹) (by positivity))

theorem window_eventually (η : ℝ) :
    ∀ᶠ n in atTop, window n =ᶠ[𝓝 η] (fun _ => 1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt |η|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hη : |η| < (n:ℝ)+1 := by
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hη] with t ht
  apply cutoff_spec.2
  change |t| < (n:ℝ)+1 at ht
  rw [abs_mul, abs_of_pos (by positivity : 0 < ((n:ℝ)+1)⁻¹), inv_mul_lt_iff₀ (by positivity)]
  linarith

private theorem const_deriv (j : ℕ) :
    iteratedDeriv j (fun _ : ℝ => (1 : ℂ)) = fun _ => if j = 0 then 1 else 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    simp only [deriv_const, Nat.succ_ne_zero, if_false]

theorem window_limit (η : ℝ) (j : ℕ) :
    Tendsto (fun n => (deriv^[j] (window n)) η) atTop (𝓝 (if j = 0 then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [window_eventually η] with n hn
  rw [← iteratedDeriv_eq_iterate,hn.iteratedDeriv_eq j,const_deriv]

theorem window_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n η, ‖(deriv^[j] (window n)) η‖ ≤ C := by
  have hc : ContDiff ℝ j cutoff := contDiff_infty.mp cutoff_spec.1.1 j
  have hk : HasCompactSupport (iteratedDeriv j cutoff) := by
    clear hc
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using cutoff_spec.1.compact
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hd := hc.continuous_iteratedDeriv j le_rfl
  obtain ⟨C,hC⟩ := hd.norm.bddAbove_range_of_hasCompactSupport hk.norm
  have h (t : ℝ) : ‖iteratedDeriv j cutoff t‖ ≤ C := hC (mem_range_self t)
  refine ⟨C,(norm_nonneg _).trans (h 0),?_⟩
  intro n η
  unfold window
  rw [← iteratedDeriv_eq_iterate,iteratedDeriv_comp_const_smul hc]
  dsimp only
  rw [norm_smul,norm_pow,Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹)]
  apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (h _)
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by simp))

end
end OnePatch.Physical.Geometry.Frequency
