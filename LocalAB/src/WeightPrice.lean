import OrderedChoice

/-! A single price for the pure weight terms and adjoint rows.
The parameter M bounds both A and the fixed reference jets. -/
namespace OnePatch.Physical.Geometry
noncomputable section

variable (ι : Type*) [Fintype ι] {A M ρ h : ℝ}

def weightP (M : ℝ) : ℝ :=
  16*M^3 + 2*M + (Fintype.card ι : ℝ)*(8*M*M)

def weightC (M : ℝ) : ℝ := 3*M*weightP ι M

theorem le_weightP (hm : 1 ≤ M) : M ≤ weightP ι M := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  unfold weightP
  linarith only [hm',show 0 ≤ 16*M^3 by positivity,
    show 0 ≤ (Fintype.card ι : ℝ)*(8*M*M) by positivity]

theorem weightP_two (hm : 1 ≤ M) : 2*weightP ι M ≤ weightC ι M := by
  have hp := zero_le_one.trans (hm.trans (le_weightP ι hm))
  exact mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 3*M) hp

theorem le_weightC (hm : 1 ≤ M) : M ≤ weightC ι M := by
  have hp := le_weightP ι hm
  linarith only [hm,hp,weightP_two ι hm]

theorem weightC_one (hm : 1 ≤ M) : 1 ≤ weightC ι M := hm.trans (le_weightC ι hm)

namespace WeightPrice

theorem real (hm : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M) (hr : 0 ≤ ρ) :
    A ^ 2 * (2 ^ 3 * (M+M) * (M*ρ)) +
      (Fintype.card ι : ℝ)*(A * (2 ^ 3 * M * (M*ρ))) ≤ A * (weightP ι M * ρ) := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  unfold weightP
  linarith only [mul_le_mul_of_nonneg_right ha' (show 0 ≤ 16*A*M^2*ρ by positivity),
    show 0 ≤ 2*A*M*ρ by positivity]

theorem imag (hm : 1 ≤ M) (ha : 0 ≤ A) (hr : 0 ≤ ρ) (hh : h ≤ 1) :
    A * (M*ρ + h*(M*ρ)) +
      (Fintype.card ι : ℝ)*(A * (2 ^ 3 * M * (M*ρ))) ≤ A * (weightP ι M * ρ) := by
  have hm' : 0 ≤ M := zero_le_one.trans hm
  unfold weightP
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ A*M*ρ by positivity),
    show 0 ≤ 16*A*M^3*ρ by positivity]

theorem small (hm : 1 ≤ M) (ha : 0 ≤ A) (hr : 0 ≤ ρ) :
    A*(weightP ι M*ρ) ≤ A*(weightC ι M*ρ) := by
  have hp : 0 ≤ weightP ι M := zero_le_one.trans (hm.trans (le_weightP ι hm))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by linarith only [hp,weightP_two ι hm]) hr) ha

theorem twice (hm : 1 ≤ M) (ha : 0 ≤ A) (hr : 0 ≤ ρ) :
    A*(weightP ι M*ρ) + A*(weightP ι M*ρ) ≤ A*(weightC ι M*ρ) := by
  linarith only [mul_le_mul_of_nonneg_right (weightP_two ι hm) (mul_nonneg ha hr)]

theorem basic (hm : 1 ≤ M) (ha' : A ≤ M) (hr : 0 ≤ ρ) :
    A*(weightP ι M*ρ) ≤ weightC ι M*ρ := by
  have hp : 0 ≤ weightP ι M := zero_le_one.trans (hm.trans (le_weightP ι hm))
  unfold weightC
  linarith only [mul_le_mul_of_nonneg_right (show A ≤ 3*M by linarith only [hm,ha'])
    (mul_nonneg hp hr)]

theorem large (hm : 1 ≤ M) (ha : 0 ≤ A) (ha' : A ≤ M) (hr' : ρ ≤ 1) :
    A*(weightP ι M*ρ) + A*(weightP ι M*ρ) + A*M ≤ weightC ι M := by
  have hp : 0 ≤ weightP ι M := zero_le_one.trans (hm.trans (le_weightP ι hm))
  unfold weightC
  linarith only [mul_le_mul_of_nonneg_left hr' (mul_nonneg ha hp),
    mul_le_mul_of_nonneg_left (le_weightP ι hm) ha,
    mul_le_mul_of_nonneg_right ha' hp]

end WeightPrice
end
end OnePatch.Physical.Geometry
