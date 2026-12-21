import OrderedChoice

/-! Constants for normal ordering a single radial monomial.
A path of length ≤ 3 starts at order eleven. After the two
orderings we still have four derivatives in every direction. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex
open scoped ComplexConjugate
noncomputable section

def pathRate (M : ℝ) := (2:ℝ)^11*M*M + 1

def pathCap (M : ℝ) (n : ℕ) := pathRate M ^ n * (M*M)

def tailCap (M : ℝ) := 2 * ((2:ℝ)^8 * M * pathCap M 3)

variable {M A h K σ : ℝ}

theorem pathRate_one (M : ℝ) : 1 ≤ pathRate M := by
  unfold pathRate
  nlinarith [sq_nonneg M]

theorem pathCap_nonneg (M : ℝ) (n : ℕ) : 0 ≤ pathCap M n :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (pathRate_one M)) _) (mul_self_nonneg _)

theorem pathCap_mono (M : ℝ) {n m : ℕ} (hn : n ≤ m) : pathCap M n ≤ pathCap M m :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (pathRate_one M) hn) (mul_self_nonneg _)

theorem tailCap_nonneg (hM : 1 ≤ M) : 0 ≤ tailCap M :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hM))
    (pathCap_nonneg _ _))

theorem pathCap_step (hM : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (n : ℕ) :
    let b := (2:ℝ)^(11-(n+1)) * (A*M) * pathCap M n + h * pathCap M n
    b ≤ pathCap M (n+1) ∧ b ≤ pathCap M (n+1)*(A+h) := by
  have hm := zero_le_one.trans hM
  have hn := pathCap_nonneg M n
  have hp : (2:ℝ)^(11-(n+1)) ≤ (2:ℝ)^11 :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have he : pathCap M (n+1) = ((2:ℝ)^11*M*M + 1) * pathCap M n := by
    rw [pathCap, pow_succ', mul_assoc]
    rfl
  dsimp only
  rw [he]
  constructor
  · rw [add_mul, one_mul]
    apply add_le_add _ (mul_le_of_le_one_left hn hh')
    apply mul_le_mul_of_nonneg_right _ hn
    rw [mul_assoc]
    exact mul_le_mul hp (mul_le_mul_of_nonneg_right ha' hm) (by positivity) (by norm_num)
  · have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp.trans (le_mul_of_one_le_right (by norm_num) hM))
        (mul_nonneg ha hm)) hn
    have h₂ : 0 ≤ (2:ℝ)^11*M*M * pathCap M n*h + pathCap M n*A := by positivity
    linarith only [h₁,h₂]

theorem scaled_I_norm (ha : 0 ≤ A) : ‖-I*(A:ℂ)‖ = A := by
  rw [norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_of_nonneg ha]

theorem half_norm : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by
  rw [norm_div,norm_one,norm_ofNat]

theorem halfI_norm : ‖(-I/2:ℂ)‖ = (1/2:ℝ) := by
  rw [norm_div,norm_neg,norm_I,norm_ofNat]

theorem coeff_conj_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : Coef X) :
    Normal.conjugate (a*b) = Normal.conjugate a * Normal.conjugate b := by
  apply Subtype.ext
  funext x
  exact map_mul (starRingEnd ℂ) (a.val x) (b.val x)

theorem coeff_conj_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Normal.conjugate (1:Coef X) = 1 := by
  apply Subtype.ext
  funext x
  exact map_one (starRingEnd ℂ)

theorem tail_top {n : ℕ} {p : Normal.Path (n+1)} (h₁ : p 0 = true)
    (h₂ : Fin.tail p = fun _ : Fin n => true) : p = fun _ => true := by
  funext i
  refine Fin.cases h₁ ?_ i
  intro j
  exact congrFun h₂ j

end
end OnePatch.Physical.Geometry
