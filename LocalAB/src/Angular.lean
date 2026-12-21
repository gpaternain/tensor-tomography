import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Angular analyticity: the principal positive commutator

Section 3 of `one_patch_revised.tex`. The main result `test_estimate`
differentiates the rational Fourier weight along the characteristic of H
in any real inner product space and bounds the quadratic form pointwise.
`absorb_energy` and `decay` give the quantitative conclusion conditional
on the integrated estimates. `low_frequency` and `inverse_formula` check
two other steps at the multiplier level. Operator bounds, localisation,
Fourier integration and recovery of analyticity remain separate steps.
-/

open Real
open scoped RealInnerProductSpace

namespace OnePatch.Angular
noncomputable section

/-- The rational multiplier as a function of B, with T = B + κ and k = 8. -/
def W (N : ℕ) (κ x : ℝ) : ℝ := x ^ 8 * (x / (x + κ)) ^ N

/-- The logarithmic derivative B ∂ᵦ log W. -/
def M (N : ℕ) (κ x : ℝ) : ℝ := 8 + N * κ / (x + κ)

section Scalar

variable {κ : ℝ} (N : ℕ)

theorem M_bounds (hκ : 0 ≤ κ) {x : ℝ} (hx : 0 < x) :
    8 ≤ M N κ x ∧ M N κ x ≤ 8 + N := by
  have hp : 0 < x + κ := by positivity
  unfold M
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · exact add_le_add_left ((div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx.le) (by positivity))) _

theorem log_W (hκ : 0 ≤ κ) {x : ℝ} (hx : 0 < x) :
    log (W N κ x) = 8 * log x + N * (log x - log (x + κ)) := by
  unfold W
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_div hx.ne' (by positivity)]
  norm_num

variable {b : ℝ → ℝ} {z : ℝ}

theorem logW_hasDerivAt (hκ : 0 ≤ κ) (hp : ∀ u, 0 < b u)
    (hb : DifferentiableAt ℝ b z) :
    HasDerivAt (fun u => log (W N κ (b u)))
      (M N κ (b z) * (deriv b z / b z)) z := by
  have h := hp z
  have ht : 0 < b z + κ := by positivity
  have eq : (fun u => log (W N κ (b u))) =
      (fun u => 8 * log (b u) + N * (log (b u) - log (b u + κ))) :=
    funext fun u => log_W N hκ (hp u)
  rw [eq]
  have hL := hb.hasDerivAt.log h.ne'
  have hT := (hb.hasDerivAt.add_const κ).log ht.ne'
  convert (hL.const_mul 8).add ((hL.sub hT).const_mul (N : ℝ)) using 1
  unfold M
  field_simp
  ring

theorem M_hasDerivAt (hκ : 0 ≤ κ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (M N κ) (-(N * κ) / (x + κ) ^ 2) x := by
  convert (((hasDerivAt_const x ((N : ℝ) * κ)).div
    ((hasDerivAt_id' x).add_const κ) (by positivity)).const_add 8) using 1
  ring

theorem coefficient (hκ : 0 ≤ κ) {x : ℝ} (hx : 0 < x) :
    3 * M N κ x + x * deriv (M N κ) x =
      2 * M N κ x + 8 + N * (κ / (x + κ)) ^ 2 := by
  rw [(M_hasDerivAt N hκ hx).deriv]
  unfold M
  have ht : 0 < x + κ := by positivity
  field_simp
  ring

/-- The symmetric square and the commutator along a positive C² curve. -/
def mainForm (N : ℕ) (κ : ℝ) (b : ℝ → ℝ) (z : ℝ) : ℝ :=
  let L := fun u => log (W N κ (b u))
  deriv (deriv L) z + 4 / M N κ (b z) * (deriv L z) ^ 2

theorem mainForm_eq (hκ : 0 ≤ κ) (hp : ∀ u, 0 < b u)
    (hb : ∀ u, DifferentiableAt ℝ b u) (h₂ : DifferentiableAt ℝ (deriv b) z) :
    mainForm N κ b z =
      M N κ (b z) * (deriv (deriv b) z / b z) +
      (2 * M N κ (b z) + 8 + N * (κ / (b z + κ)) ^ 2) * (deriv b z / b z) ^ 2 := by
  have h := hp z
  have hm : 0 < M N κ (b z) := lt_of_lt_of_le (by norm_num) (M_bounds N hκ h).1
  have hL : deriv (fun u => log (W N κ (b u))) =
      (fun u => M N κ (b u) * (deriv b u / b u)) :=
    funext fun u => (logW_hasDerivAt N hκ hp (hb u)).deriv
  have hM := (M_hasDerivAt N hκ h).differentiableAt.hasDerivAt.comp z (hb z).hasDerivAt
  have hD := h₂.hasDerivAt.div (hb z).hasDerivAt h.ne'
  have hLine := (hM.mul hD).deriv
  unfold mainForm
  dsimp only
  rw [hL, ← coefficient N hκ h]
  simp only [Function.comp_def] at hLine
  rw [hLine]
  field_simp
  ring

end Scalar

section Characteristic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (s t : ℝ) (η ξ : E)

/-- Along the integral curve z ↦ (t + z, η − z ξ) of H = ∂ₜ − ξ · ∂η. -/
def B (z : ℝ) : ℝ := s ^ 2 + exp ((t + z) ^ 2) * ‖η - z • ξ‖ ^ 2

@[simp] theorem B_zero : B s t η ξ 0 = s ^ 2 + exp (t ^ 2) * ‖η‖ ^ 2 := by
  simp [B]

theorem B_pos (hs : 0 < s) (z : ℝ) : 0 < B s t η ξ z := by
  unfold B
  positivity

private theorem norm_shift (a : ℝ) :
    ‖η - a • ξ‖ ^ 2 = ‖η‖ ^ 2 - 2 * a * ⟪η, ξ⟫ + a ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

private theorem shiftedNorm_hasDerivAt (z : ℝ) :
    HasDerivAt (fun u : ℝ => ‖η - u • ξ‖ ^ 2)
      (2 * z * ‖ξ‖ ^ 2 - 2 * ⟪η, ξ⟫) z := by
  have h := hasDerivAt_id' z
  simp only [norm_shift]
  convert ((((h.const_mul 2).mul_const ⟪η, ξ⟫).const_sub (‖η‖ ^ 2)).add
    ((h.pow 2).mul_const (‖ξ‖ ^ 2))) using 1
  ring

private theorem a_hasDerivAt (z : ℝ) :
    HasDerivAt (fun u => exp ((t + u) ^ 2))
      (2 * (t + z) * exp ((t + z) ^ 2)) z := by
  convert (((hasDerivAt_id' z).const_add t).pow 2).exp using 1
  ring

theorem B_hasDerivAt (z : ℝ) :
    HasDerivAt (B s t η ξ) (exp ((t + z) ^ 2) *
      (2 * (t + z) * ‖η - z • ξ‖ ^ 2 + (2 * z * ‖ξ‖ ^ 2 - 2 * ⟪η, ξ⟫))) z := by
  convert ((a_hasDerivAt t z).mul (shiftedNorm_hasDerivAt η ξ z)).const_add
    (s ^ 2) using 1
  ring

/-- A second square completion gives the explicit factor one on both norms. -/
theorem B_second_hasDerivAt :
    HasDerivAt (deriv (B s t η ξ)) (exp (t ^ 2) *
      (‖ξ‖ ^ 2 + ‖ξ - (4 * t) • η‖ ^ 2 + (2 - 12 * t ^ 2) * ‖η‖ ^ 2)) 0 := by
  have hB : deriv (B s t η ξ) = (fun z => exp ((t + z) ^ 2) *
      (2 * (t + z) * ‖η - z • ξ‖ ^ 2 + (2 * z * ‖ξ‖ ^ 2 - 2 * ⟪η, ξ⟫))) :=
    funext fun z => (B_hasDerivAt s t η ξ z).deriv
  rw [hB]
  have h := hasDerivAt_id' (0 : ℝ)
  have h₂ := (((h.const_add t).const_mul 2).mul (shiftedNorm_hasDerivAt η ξ 0)).add
    (((h.const_mul 2).mul_const (‖ξ‖ ^ 2)).sub_const (2 * ⟪η, ξ⟫))
  convert (a_hasDerivAt t 0).mul h₂ using 1
  rw [norm_shift ξ η, real_inner_comm ξ η]
  simp only [zero_smul, sub_zero, add_zero]
  ring

theorem B_second_lower (ht : |t| ≤ 1/4) :
    exp (t ^ 2) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ deriv (deriv (B s t η ξ)) 0 := by
  rw [(B_second_hasDerivAt s t η ξ).deriv]
  have ht' : 1 ≤ 2 - 12 * t ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg t) ht
    rw [← sq, sq_abs] at h
    linarith
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact add_le_add (le_add_of_nonneg_right (sq_nonneg _))
    (le_mul_of_one_le_left (sq_nonneg _) ht')

end Characteristic

section Coercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ s t : ℝ} (N : ℕ) (η ξ : E)

theorem principal_lower (hκ : 0 ≤ κ) (hs : 0 < s) (ht : |t| ≤ 1/4) :
    M N κ (B s t η ξ 0) * ((‖ξ‖ ^ 2 + ‖η‖ ^ 2) / (s ^ 2 + ‖η‖ ^ 2)) ≤
      mainForm N κ (B s t η ξ) 0 := by
  have hb := B_pos s t η ξ hs
  have hm : 0 < M N κ (B s t η ξ 0) :=
    lt_of_lt_of_le (by norm_num) (M_bounds N hκ (hb 0)).1
  rw [mainForm_eq N hκ hb (fun z => (B_hasDerivAt s t η ξ z).differentiableAt)
    (B_second_hasDerivAt s t η ξ).differentiableAt]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hm.le) (by positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right (B_second_lower s t η ξ ht) (hb 0).le)
  apply (div_le_div_iff₀ (by positivity) (hb 0)).mpr
  have hB : B s t η ξ 0 ≤ exp (t ^ 2) * (s ^ 2 + ‖η‖ ^ 2) := by
    rw [B_zero, mul_add]
    exact add_le_add_right
      (le_mul_of_one_le_left (sq_nonneg s) (one_le_exp (sq_nonneg t))) _
  calc
    _ ≤ (‖ξ‖ ^ 2 + ‖η‖ ^ 2) * (exp (t ^ 2) * (s ^ 2 + ‖η‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by ring

/-- Explicit energy multiplier with the low frequency correction in Section 3.
This is uniform in N, κ, s and the dimension of the inner product space. -/
theorem coercivity (hκ : 0 ≤ κ) (hs : 0 < s) (ht : |t| ≤ 1/4) :
    M N κ (B s t η ξ 0) / 2 * (1 + ‖ξ‖ ^ 2 / (s ^ 2 + ‖η‖ ^ 2)) -
        (if ‖η‖ ≤ s then (8 + (N : ℝ)) / 2 else 0) ≤
      mainForm N κ (B s t η ξ) 0 := by
  have hm := M_bounds N hκ (B_pos s t η ξ hs 0)
  have hp : 0 < M N κ (B s t η ξ 0) := by linarith [hm.1]
  have hd : 0 < s ^ 2 + ‖η‖ ^ 2 := by positivity
  refine le_trans ?_ (principal_lower N η ξ hκ hs ht)
  rw [add_div (‖ξ‖ ^ 2) (‖η‖ ^ 2)]
  have hξ : 0 ≤ M N κ (B s t η ξ 0) * (‖ξ‖ ^ 2 / (s ^ 2 + ‖η‖ ^ 2)) := by
    positivity
  split
  · have hη : 0 ≤ M N κ (B s t η ξ 0) * (‖η‖ ^ 2 / (s ^ 2 + ‖η‖ ^ 2)) := by
      positivity
    linarith only [hξ, hη, hm.2]
  · rename_i hn
    have hη : (1 : ℝ) / 2 ≤ ‖η‖ ^ 2 / (s ^ 2 + ‖η‖ ^ 2) := by
      apply (le_div_iff₀ hd).mpr
      nlinarith [lt_of_not_ge hn]
    linarith only [hξ, mul_le_mul_of_nonneg_left hη hp.le]

end Coercivity

section Commutator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {κ s : ℝ} (N : ℕ) (t : ℝ) (η ξ : E)

/-- Applied to an arbitrary differentiable test curve, [−H log W, H]
is multiplication by H² log W. The test space may be ℂ over ℝ. -/
theorem commutator (hκ : 0 ≤ κ) (hs : 0 < s) (v : ℝ → F)
    (hv : DifferentiableAt ℝ v 0) :
    let L := fun z => log (W N κ (B s t η ξ z))
    (-deriv L 0) • deriv v 0 - deriv (fun z => (-deriv L z) • v z) 0 =
      deriv (deriv L) 0 • v 0 := by
  intro L
  have hb := B_pos s t η ξ hs
  have dB := fun z => (B_hasDerivAt s t η ξ z).differentiableAt
  have hL : deriv L = (fun z =>
      M N κ (B s t η ξ z) * (deriv (B s t η ξ) z / B s t η ξ z)) :=
    funext fun z => (logW_hasDerivAt N hκ hb (dB z)).deriv
  have h₂ : DifferentiableAt ℝ (deriv L) 0 := by
    rw [hL]
    exact ((M_hasDerivAt N hκ (hb 0)).differentiableAt.comp 0 (dB 0)).mul
      ((B_second_hasDerivAt s t η ξ).differentiableAt.div (dB 0) (hb 0).ne')
  rw [(h₂.hasDerivAt.neg.smul hv.hasDerivAt).deriv, neg_smul, neg_smul]
  simp [sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

end Commutator

section Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The exact identity behind the symmetric/skew lower bound. -/
theorem split_energy (S Y : H → H)
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫) (v : H) :
    ‖S v + Y v‖ ^ 2 = ‖S v‖ ^ 2 + ‖Y v‖ ^ 2 + ⟪S (Y v) - Y (S v), v⟫ := by
  rw [norm_add_sq_real, inner_sub_left, hS (Y v) v, hY (S v) v, real_inner_comm (Y v) (S v)]
  ring

/-- Retain 4/M of the main square at a cost of 8/M on its error. -/
theorem retain_square (u r : H) {m : ℝ} (hm : 8 ≤ m) :
    4 / m * ‖u‖ ^ 2 - 8 / m * ‖r‖ ^ 2 ≤ ‖u + r‖ ^ 2 := by
  have hm' : 0 < m := by linarith
  have h := sq_nonneg ‖u + r + r‖
  rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real] at h
  have h₀ : 4 * ‖u‖ ^ 2 - 8 * ‖r‖ ^ 2 ≤ 8 * ‖u + r‖ ^ 2 := by
    rw [norm_add_sq_real]
    linarith only [h]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  exact (div_le_iff₀ hm').mpr (h₀.trans (by
    rw [mul_comm _ m]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)))

/-- The full pointwise estimate on a differentiable Fourier test curve.
The arbitrary residual r represents the symmetric error at this frequency.
The right side includes the actual commutator, so the sign, the retained
square and the frequency correction are verified together. -/
theorem test_estimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) {κ s t : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (ht : |t| ≤ 1/4)
    (η ξ : E) (v : ℝ → H) (hv : DifferentiableAt ℝ v 0) (r : H) :
    let L := fun z => log (W N κ (B s t η ξ z))
    let m := M N κ (B s t η ξ 0)
    (m / 2 * (1 + ‖ξ‖ ^ 2 / (s ^ 2 + ‖η‖ ^ 2)) -
      (if ‖η‖ ≤ s then (8 + (N : ℝ)) / 2 else 0)) * ‖v 0‖ ^ 2 ≤
    ‖(-deriv L 0) • v 0 + r‖ ^ 2 + 8 / m * ‖r‖ ^ 2 +
      ⟪(-deriv L 0) • deriv v 0 - deriv (fun z => (-deriv L z) • v z) 0, v 0⟫ := by
  intro L m
  have hC : (-deriv L 0) • deriv v 0 - deriv (fun z => (-deriv L z) • v z) 0 =
      deriv (deriv L) 0 • v 0 := commutator N t η ξ hκ hs v hv
  rw [hC, real_inner_smul_left, real_inner_self_eq_norm_sq]
  refine (mul_le_mul_of_nonneg_right (coercivity N η ξ hκ hs ht) (sq_nonneg ‖v 0‖)).trans ?_
  have hm : 8 ≤ m := (M_bounds N hκ (B_pos s t η ξ hs 0)).1
  have hr := retain_square ((-deriv L 0) • v 0) r hm
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq] at hr
  change (deriv (deriv L) 0 + 4 / m * (deriv L 0) ^ 2) * ‖v 0‖ ^ 2 ≤ _
  linarith only [hr]

end Energy

section Absorption

/-- After integration, U and R are the squared M⁻¹ᐟ²-weighted norms of the
principal and error parts of the symmetric term. C is the principal
commutator form, p is the low frequency norm, E is the full energy.
Here S and Y denote the *full* symmetric and skew parts respectively. -/
theorem absorb_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (S Y : H → H) (v : H)
    (hS : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫)
    (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫)
    {δ E U R C p : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ 1/8) (hE : 0 ≤ E)
    (hretain : 4 * U - 8 * R ≤ ‖S v‖ ^ 2)
    (hprincipal : E / 2 - (8 + (N : ℝ)) / 2 * p ^ 2 ≤ 4 * U + C)
    (hR : R ≤ δ ^ 2 * E)
    (hcomm : C - δ * E ≤ ⟪S (Y v) - Y (S v), v⟫) :
    E ≤ 4 * ‖S v + Y v‖ ^ 2 + 2 * (8 + (N : ℝ)) * p ^ 2 := by
  rw [split_energy S Y hS hY]
  have hδ' : 8 * δ ^ 2 + δ ≤ 1/4 := by
    nlinarith [mul_self_le_mul_self hδ hsmall]
  linarith only [hprincipal, hretain, hR, hcomm, sq_nonneg ‖Y v‖,
    mul_le_mul_of_nonneg_right hδ' hE]

private theorem power_comparison (N : ℕ) :
    (9 + (N : ℝ)) * ((1 : ℝ) / 3) ^ N * (1 / 3) ^ N ≤
      9 * ((1 : ℝ) / 2) ^ N * (1 / 2) ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Nat.cast_succ, pow_succ, pow_succ]
    have h : 0 ≤ (8 + (N : ℝ)) * ((1 : ℝ) / 3) ^ N * (1 / 3) ^ N := by positivity
    have h' : 0 ≤ ((1 : ℝ) / 3) ^ N * (1 / 3) ^ N := by positivity
    linarith only [ih, h, h']

/-- The remaining low frequency absorption. Here v, f and p are the norms
of the input V, the output ℒV and Πₛ V, and c is the coefficient O(1/s).
A common upper bound K·3⁻ᴺ on the two tails gives 3K·2⁻ᴺ on v. -/
theorem decay (N : ℕ) {v f p K c : ℝ}
    (hf : 0 ≤ f) (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hc : (8 + (N : ℝ)) * c ^ 2 ≤ 1)
    (henergy : 8 * v ^ 2 ≤ 4 * f ^ 2 + 2 * (8 + (N : ℝ)) * p ^ 2)
    (houtput : f ≤ K * (1 / 3) ^ N)
    (hlow : p ≤ K * (1 / 3) ^ N + c * v) :
    v ≤ 3 * K * (1 / 2) ^ N := by
  have h₁ := mul_self_le_mul_self hf houtput
  have h₂ : p ^ 2 ≤ 2 * (K * (1 / 3) ^ N) ^ 2 + 2 * (c * v) ^ 2 := by
    linarith only [mul_self_le_mul_self hp hlow, sq_nonneg (K * (1 / 3) ^ N - c * v)]
  have h₃ : v ^ 2 ≤ (9 + (N : ℝ)) * (K * (1 / 3) ^ N) ^ 2 := by
    linarith only [henergy, h₁,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8 + (N : ℝ) by positivity),
      mul_le_mul_of_nonneg_right hc (sq_nonneg v)]
  have h₄ : v ^ 2 ≤ (3 * K * (1 / 2) ^ N) ^ 2 := by
    linarith only [h₃, mul_le_mul_of_nonneg_left (power_comparison N) (sq_nonneg K)]
  exact le_of_sq_le_sq h₄ (by positivity)

end Absorption

section Inversion

/-- Exact inverse used to extract high powers of the elliptic resolvent. -/
theorem inverse_formula (N : ℕ) {κ x : ℝ} (hκ : 0 ≤ κ) (hx : 0 < x) :
    (∑ j ∈ Finset.range (N + 1),
      ((N.choose j : ℝ) * κ ^ j / x ^ (j + 8)) * W N κ x) = 1 := by
  have ht : 0 < x + κ := by positivity
  have he (j : ℕ) :
      ((N.choose j : ℝ) * κ ^ j / x ^ (j + 8)) * W N κ x =
        ((κ / x) ^ j * 1 ^ (N - j) * N.choose j) * (x / (x + κ)) ^ N := by
    unfold W
    rw [pow_add, div_pow κ x, one_pow]
    field_simp
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← add_pow, ← mul_pow,
    show (κ / x + 1) * (x / (x + κ)) = 1 by field_simp; ring, one_pow]

private theorem exp_half_le_two : exp (1 / 2) ≤ 2 := by
  refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans ?_
  norm_num

/-- Polynomial loss in the multiplier is harmless, with explicit constants. -/
private theorem polynomial_loss (N : ℕ) :
    (N : ℝ) ^ 16 ≤ (2 : ℝ) ^ 16 * (Nat.factorial 16 : ℝ) * 2 ^ N := by
  have hp := pow_div_factorial_le_exp ((N : ℝ) * (1 / 2)) (by positivity) 16
  rw [exp_nat_mul] at hp
  have hb := hp.trans (pow_le_pow_left₀ (exp_pos _).le exp_half_le_two N)
  have hf : 0 < (Nat.factorial 16 : ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp hb
  linarith only [h]

/-- The full unweighted multiplier at |η| ≤ 4s. This supplies the factor
4⁻ᴺ before applying the smooth weight. D ≥ 16 suffices on this time interval. -/
theorem low_frequency {E : Type*} [NormedAddCommGroup E]
    {D A t : ℝ} {N : ℕ} (hD : 16 ≤ D) (hA : 0 < A) (hN : 0 < N)
    (ht : |t| ≤ 1/4) (η : E) (hη : ‖η‖ ≤ 4 * (A * N)) :
    let s := A * (N : ℝ)
    let κ := (D ^ 2 - 1) * s ^ 2
    let x := s ^ 2 + exp (t ^ 2) * ‖η‖ ^ 2
    0 ≤ W N κ x ∧
      W N κ x ≤ 25 ^ 8 * (2 * A) ^ 16 * (Nat.factorial 16 : ℝ) * (1 / 4) ^ N := by
  intro s κ x
  have hs : 0 < s := by unfold s; positivity
  have hx : 0 < x := by unfold x; positivity
  have ht' : exp (t ^ 2) ≤ 3/2 := by
    have hb := mul_self_le_mul_self (abs_nonneg t) ht
    rw [← sq, sq_abs] at hb
    refine (exp_bound_div_one_sub_of_interval (sq_nonneg t) (by linarith)).trans ?_
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hsmall : x ≤ 25 * s ^ 2 := by
    change ‖η‖ ≤ 4 * s at hη
    unfold x
    linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg ‖η‖),
      mul_self_le_mul_self (norm_nonneg η) hη]
  have hlarge : 256 * s ^ 2 ≤ x + κ := by
    have hsq : 256 ≤ D ^ 2 := by nlinarith
    unfold x κ
    linarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg s),
      mul_nonneg (exp_pos (t ^ 2)).le (sq_nonneg ‖η‖)]
  have hp : 0 < x + κ := lt_of_lt_of_le (by positivity) hlarge
  have hratio : x / (x + κ) ≤ 1/8 := by
    apply (div_le_iff₀ hp).mpr
    refine hsmall.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hlarge (by norm_num : (0 : ℝ) ≤ 1/8)))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg s)
  unfold W
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (25 * s ^ 2) ^ 8 * ((1 : ℝ) / 8) ^ N :=
      mul_le_mul (pow_le_pow_left₀ hx.le hsmall 8)
        (pow_le_pow_left₀ (by positivity) hratio N) (by positivity) (by positivity)
    _ = 25 ^ 8 * A ^ 16 * (N : ℝ) ^ 16 * ((1 : ℝ) / 8) ^ N := by unfold s; ring
    _ ≤ 25 ^ 8 * A ^ 16 * (2 ^ 16 * (Nat.factorial 16 : ℝ) * 2 ^ N) *
          ((1 : ℝ) / 8) ^ N :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (polynomial_loss N) (by positivity)) (by positivity)
    _ = _ := by
      rw [show ((1 : ℝ) / 4) = 2 * (1 / 8) by norm_num, mul_pow _ _ N]
      ring

end Inversion

end
end OnePatch.Angular
