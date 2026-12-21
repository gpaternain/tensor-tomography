import Angular
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Uniform moderation in the slope frequency for the weights of §3.
The exponents are arbitrary fixed reals. No bound on N or κ is used. -/
namespace OnePatch.Angular
open Real
noncomputable section
set_option maxHeartbeats 1400000

variable {E : Type*} [NormedAddCommGroup E]

def lambda (s : ℝ) (η : E) := √(s ^ 2 + ‖η‖ ^ 2)
def slopeB (s t : ℝ) (η : E) := s ^ 2 + exp (t ^ 2) * ‖η‖ ^ 2

variable {s t κ : ℝ}

theorem lambda_pos (hs : 1 ≤ s) (η : E) : 0 < lambda s η := by
  have h := zero_lt_one.trans_le hs
  unfold lambda
  positivity

theorem lambda_ratio (hs : 1 ≤ s) (η ζ : E) :
    lambda s η / lambda s ζ ≤ 1 + ‖η - ζ‖ := by
  have hd := norm_nonneg (η-ζ)
  have h : ‖ζ‖ ≤ lambda s ζ :=
    le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have h' : 1 ≤ lambda s ζ :=
    hs.trans (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have hr : lambda s η ≤ lambda s ζ + ‖η-ζ‖ := by
    apply sqrt_le_iff.mpr
    refine ⟨add_nonneg (lambda_pos hs _).le hd,?_⟩
    have hsq : lambda s ζ ^ 2 = s ^ 2 + ‖ζ‖ ^ 2 := sq_sqrt (by positivity)
    have hη : ‖η‖ ≤ ‖ζ‖ + ‖η-ζ‖ := by linarith [norm_sub_norm_le η ζ]
    nlinarith [mul_le_mul_of_nonneg_right h hd,mul_self_le_mul_self (norm_nonneg _) hη]
  rw [div_le_iff₀ (lambda_pos hs _),add_mul,one_mul]
  exact hr.trans (add_le_add le_rfl (le_mul_of_one_le_right hd h'))

theorem slopeB_pos (hs : 1 ≤ s) (t : ℝ) (η : E) : 0 < slopeB s t η := by
  have h := zero_lt_one.trans_le hs
  unfold slopeB
  positivity

private theorem denominator (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ) (η ζ : E) :
    slopeB s t ζ + κ ≤ 2 * exp (1/16) * (1 + ‖η-ζ‖)^2 * (slopeB s t η + κ) := by
  have hd := norm_nonneg (η-ζ)
  have ha : exp (t^2) ≤ exp (1/16) := by
    apply exp_le_exp.mpr
    nlinarith [sq_abs t,mul_self_le_mul_self (abs_nonneg t) ht]
  have ha' : 1 ≤ exp (1/16) := one_le_exp (by norm_num)
  have hη : ‖ζ‖ ≤ ‖η‖ + ‖η-ζ‖ := by
    have h := norm_sub_norm_le ζ η
    rw [norm_sub_rev] at h
    linarith
  have he : 1 ≤ slopeB s t η + κ := by
    unfold slopeB
    nlinarith [mul_nonneg (exp_pos (t^2)).le (sq_nonneg ‖η‖)]
  have hq : ‖ζ‖^2 ≤ 2 * ‖η‖^2 + 2 * ‖η-ζ‖^2 := by
    nlinarith [sq_nonneg (‖η‖ - ‖η-ζ‖),mul_self_le_mul_self (norm_nonneg _) hη]
  let u := slopeB s t η + κ
  calc
    _ ≤ 2 * u + 2 * exp (t^2) * ‖η-ζ‖^2 := by
      unfold u slopeB
      nlinarith [mul_le_mul_of_nonneg_left hq (exp_pos (t^2)).le,sq_nonneg s]
    _ ≤ 2 * exp (1/16) * u + 2 * exp (1/16) * ‖η-ζ‖^2 * u := by
      have hu : 1 ≤ u := he
      have hp : 0 ≤ u := zero_le_one.trans hu
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) ha') hp
      · exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg ‖η-ζ‖)).trans
            (le_mul_of_one_le_right (by positivity) hu)
    _ = 2 * exp (1/16) * (1 + ‖η-ζ‖^2) * u := by ring
    _ ≤ _ := by
      have hu : 0 ≤ u := zero_le_one.trans he
      change _ ≤ _ * u
      gcongr
      nlinarith

theorem M_ratio (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ) (N : ℕ) (η ζ : E) :
    M N κ (slopeB s t η) / M N κ (slopeB s t ζ) ≤
      2 * exp (1/16) * (1 + ‖η-ζ‖)^2 := by
  let C := 2 * exp (1/16) * (1 + ‖η-ζ‖)^2
  have hC : 1 ≤ C := by
    have hp : 1 ≤ 2 * exp (1/16) := by linarith [one_le_exp (by norm_num : (0:ℝ) ≤ 1/16)]
    exact one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ (by simp))
  have hη := slopeB_pos hs t η
  have hζ := slopeB_pos hs t ζ
  have hm : 0 < M N κ (slopeB s t ζ) := lt_of_lt_of_le (by norm_num) (M_bounds N hk hζ).1
  rw [div_le_iff₀ hm]
  unfold M
  rw [mul_add]
  refine add_le_add (le_mul_of_one_le_left (by norm_num) hC) ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (N:ℝ) * κ * (C * (slopeB s t η + κ)) :=
      mul_le_mul_of_nonneg_left (denominator hs ht hk η ζ) (by positivity)
    _ = _ := by unfold C; ring

private theorem power_ratio {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x / y ≤ C) (h' : y / x ≤ C) (b : ℝ) :
    x ^ b / y ^ b ≤ C ^ |b| := by
  rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hb, ← div_rpow hx.le hy.le]
    exact rpow_le_rpow (by positivity) h hb
  · rw [abs_of_nonpos hb]
    have he : x ^ b / y ^ b = (y / x) ^ (-b) := by
      rw [rpow_neg (by positivity),div_rpow hy.le hx.le,inv_div]
    rw [he]
    exact rpow_le_rpow (by positivity) h' (neg_nonneg.mpr hb)

def slopeWeight (N : ℕ) (κ s t b j : ℝ) (η : E) :=
  M N κ (slopeB s t η) ^ b * lambda s η ^ j

theorem slopeWeight_ratio (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    (N : ℕ) (b j : ℝ) (η ζ : E) :
    slopeWeight N κ s t b j η / slopeWeight N κ s t b j ζ ≤
      (2 * exp (1/16)) ^ |b| * (1 + ‖η-ζ‖) ^ (2 * |b| + |j|) := by
  have hm (x : E) : 0 < M N κ (slopeB s t x) :=
    lt_of_lt_of_le (by norm_num) (M_bounds N hk (slopeB_pos hs t x)).1
  have h₁ := power_ratio (hm η) (hm ζ) (M_ratio hs ht hk N η ζ)
    (by rw [norm_sub_rev]; exact M_ratio hs ht hk N ζ η) b
  have h₂ := power_ratio (lambda_pos hs η) (lambda_pos hs ζ) (lambda_ratio hs η ζ)
    (by rw [norm_sub_rev]; exact lambda_ratio hs ζ η) j
  unfold slopeWeight
  rw [mul_div_mul_comm]
  have h := mul_le_mul h₁ h₂ (by have := lambda_pos hs ζ; have := lambda_pos hs η; positivity)
    (by positivity)
  rw [mul_rpow (by positivity) (by positivity)] at h
  rw [rpow_add (by positivity),rpow_mul (by positivity),rpow_two,← mul_assoc]
  exact h

end
end OnePatch.Angular
