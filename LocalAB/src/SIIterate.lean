import SIIntegral
namespace OnePatch.Physical.Geometry.Contour.IVP
open Set Filter Metric Topology Function MeasureTheory
open scoped ContDiff NNReal Nat
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

open intervalIntegral
open scoped Interval
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-! The factorial estimates follow the Picard iteration argument of
Mathlib.Analysis.ODE.PicardLindelof (Yury Kudryashov and Winston Yin).
They apply here to a smooth map on the entire Banach space of paths. -/

variable (V : C(Window,Y) → C(Window,Y)) (y : Y) (L : ℝ≥0)
  (hL : ∀ f g : C(Window,Y), ∀ t, ‖V f t - V g t‖ ≤ (L:ℝ) * ‖f t - g t‖)

def picard (f : C(Window,Y)) : C(Window,Y) :=
  (constPath (Y := Y) y) + intPath (Y := Y) (V f)

theorem picard_apply (f : C(Window,Y)) (t : Window) :
    picard V y f t = y + ∫ τ in (0:ℝ)..t.1, V f (project τ) := rfl

include hL in
theorem picard_estimate {f g : C(Window,Y)} {n : ℕ} {d : ℝ}
    (h : ∀ t, dist (f t) (g t) ≤ ((L:ℝ) * |t.1 - 0|) ^ n / n ! * d) (t : Window) :
    dist (picard V y f t) (picard V y g t) ≤
      ((L:ℝ) * |t.1 - 0|) ^ (n + 1) / (n + 1)! * d := by
  simp only [dist_eq_norm, picard_apply, add_sub_add_left_eq_sub, ←
    intervalIntegral.integral_sub ((projected_continuous (V f)).intervalIntegrable _ _)
      ((projected_continuous (V g)).intervalIntegrable _ _),
    norm_integral_eq_norm_integral_uIoc] at *
  calc
    ‖∫ τ in Ι (0:ℝ) t.1, V f (project τ) - V g (project τ)‖ ≤
        ∫ τ in Ι (0:ℝ) t.1, (L:ℝ) * (((L:ℝ) * |τ - 0|) ^ n / n ! * d) := by
      refine norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc (by fun_prop)) ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun τ hτ => ?_
      refine (hL _ _ _).trans (mul_le_mul_of_nonneg_left ((h _).trans_eq ?_) L.coe_nonneg)
      have hu : τ ∈ Window := uIcc_subset_Icc (show (0:ℝ) ∈ Window by norm_num [Window])
        t.2 (Ioc_subset_Icc_self hτ)
      rw [project_of_mem hu]
    _ = ((L:ℝ) * |t.1 - 0|) ^ (n + 1) / (n + 1)! * d := by
      simp_rw [mul_pow, div_eq_mul_inv, mul_assoc, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc, div_eq_mul_inv,
        pow_succ' (L : ℝ), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv, mul_assoc]

include hL in
theorem picard_iterate (f g : C(Window,Y)) (n : ℕ) (t : Window) :
    dist ((picard V y)^[n] f t) ((picard V y)^[n] g t) ≤
      ((L:ℝ) * |t.1 - 0|) ^ n / n ! * dist f g := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact ContinuousMap.dist_apply_le_dist t
  | succ n ihn =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact picard_estimate V y L hL ihn t

include hL in
theorem picard_uniform (f g : C(Window,Y)) (n : ℕ) :
    dist ((picard V y)^[n] f) ((picard V y)^[n] g) ≤
      ((L:ℝ) * 2) ^ n / n ! * dist f g := by
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t =>
    (picard_iterate V y L hL f g n t).trans ?_
  have : |t.1 - 0| ≤ 2 := by rw [sub_zero]; exact abs_le.mpr t.2
  gcongr

theorem picard_contracting (L : ℝ≥0) :
    ∃ (N : ℕ) (K : ℝ≥0), ∀ (V : C(Window,Y) → C(Window,Y)) (y : Y),
      (∀ f g : C(Window,Y), ∀ t, ‖V f t - V g t‖ ≤ (L:ℝ) * ‖f t - g t‖) →
      ContractingWith K (picard V y)^[N] := by
  obtain ⟨N,hN⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop ((L:ℝ) * 2)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have h : (0:ℝ) ≤ ((L:ℝ) * 2) ^ N / N ! := by positivity
  exact ⟨N,⟨_,h⟩,fun V y hv => ⟨hN,LipschitzWith.of_dist_le_mul fun f g =>
    picard_uniform V y L hv f g N⟩⟩

end
end OnePatch.Physical.Geometry.Contour.IVP
