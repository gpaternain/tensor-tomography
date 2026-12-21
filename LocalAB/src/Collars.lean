import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Complex strip and cutoff estimates in §5 of the one-patch manuscript.
Here q is q₀, q*c² is q_b, δ is chosen *after* the uniform constant K.
All exponential bounds on slices concern squared norms.
-/
namespace OnePatch.Collars
open Filter Real MeasureTheory Metric
open scoped Topology
noncomputable section

variable {q c K C δ R A h L B M : ℝ}

/-- One K works for every q ∈ (0,1], with R = A_max. -/
theorem choice (hc : 0 < c) (hc' : c ≤ 1) (hR : 0 < R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 →
      let δ := q*c^2/K
      0 < δ ∧ δ ≤ 1 ∧ q*c^2 = K*δ ∧ 3*δ*R < c/4 ∧
        3*C*δ + 18*q*δ^2*R^2 ≤ q*c^2/20 := by
  obtain ⟨K,hK⟩ := exists_gt (max 1 (max (12*c*R) (20*(3*C+18*R^2))))
  have hm := max_lt_iff.mp hK
  have hs := max_lt_iff.mp hm.2
  have hk : 0 < K := zero_lt_one.trans hm.1
  refine ⟨K,hm.1.le,?_⟩
  intro q hq hq'
  let δ := q*c^2/K
  have hd : 0 < δ := by unfold δ; positivity
  have he : q*c^2 = K*δ := (mul_div_cancel₀ _ hk.ne').symm
  have hb : K*δ ≤ c^2 := by rw [← he]; exact mul_le_of_le_one_left (sq_nonneg _) hq'
  have hd' : δ ≤ 1 := calc
    δ ≤ K*δ := le_mul_of_one_le_left hd.le hm.1.le
    _ ≤ c^2 := hb
    _ ≤ 1 := pow_le_one₀ hc.le hc'
  refine ⟨hd,hd',he,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith only [mul_lt_mul_of_pos_right hs.1 hd,hb]
  · have hqd := mul_le_one₀ hq' hd.le hd'
    have hsm := mul_le_mul_of_nonneg_right hqd (show 0 ≤ δ*R^2 by positivity)
    change 3*C*δ+18*q*δ^2*R^2 ≤ q*c^2/20
    rw [he]
    nlinarith only [hsm,mul_lt_mul_of_pos_right hs.2 hd]

def rate (q c : ℝ) := q*c^2/20

/-- The squared norm exponent at |β| = b and infimum E of the real
quadratic cutoff. The Gaussian term uses the actual strip width. -/
def exponent (C q c δ h A L b E : ℝ) :=
  C*b/h - 2*(q*c^2)*L*(b/(δ*A))^2 + 2*q*L*b^2 - 2*q*L*E

theorem rate_pos (hq : 0 < q) (hc : 0 < c) : 0 < rate q c := by
  unfold rate
  positivity

theorem slice {b E : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hd : 0 < δ)
    (hh : 0 < h) (hL : 0 < L) (ha : A = h*L) (hr : A ≤ R)
    (choice : 3*C*δ + 18*q*δ^2*R^2 ≤ rate q c)
    (hb : 0 ≤ b) (hb' : b ≤ 3*δ*A) (he : 0 ≤ E) :
    exponent C q c δ h A L b E ≤ rate q c*L ∧
    (E ≥ (3*c/4)^2 ∨ b ≥ 3*δ*A/4 →
      exponent C q c δ h A L b E ≤ -20 * rate q c * L) := by
  have hA : 0 < A := by rw [ha]; positivity
  have h1 : C*b/h ≤ 3*C*δ*L := by
    rw [div_le_iff₀ hh]
    rw [ha] at hb'
    nlinarith only [mul_le_mul_of_nonneg_left hb' hC]
  have h2 : 2*q*L*b^2 ≤ 18*q*δ^2*R^2*L := by
    have hbR := hb'.trans (mul_le_mul_of_nonneg_left hr (by positivity))
    have hs := pow_le_pow_left₀ hb hbR 2
    nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ q*L by positivity)]
  have H := mul_le_mul_of_nonneg_right choice hL.le
  have hp : 0 ≤ 2*(q*c^2)*L*(b/(δ*A))^2 := by positivity
  have hx : 0 ≤ 2*q*L*E := by positivity
  unfold exponent
  refine ⟨by linarith only [h1,h2,H,hp,hx],?_⟩
  unfold rate at *
  have h0 : 0 ≤ q*c^2*L := by positivity
  rintro (h|h)
  · nlinarith only [h1,h2,H,hp,h0,mul_le_mul_of_nonneg_left h (show 0 ≤ q*L by positivity)]
  · have hz : 3/4 ≤ b/(δ*A) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h]
    have hs := pow_le_pow_left₀ (by norm_num) hz 2
    nlinarith only [h1,h2,H,hx,h0,mul_le_mul_of_nonneg_left hs h0]

theorem absorb (m : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, B*L^m ≤ exp (a*L) := by
  have ht := tendsto_exp_mul_div_rpow_atTop (m:ℝ) a ha
  filter_upwards [ht.eventually (eventually_ge_atTop B),eventually_gt_atTop 0] with L he hL
  simp only [rpow_natCast] at he
  exact (le_div_iff₀ (by positivity : 0 < L^m)).mp he

/-- Convert the holomorphic slice estimate to a Gaussian weighted slice.
H is the norm of e^{-L r² D₀(B)^{-4}} times the tuple. The variable E
is the real quadratic displacement, e a lower bound on it on this slice. -/
theorem weighted_slice {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (H E : X → ℝ) {e b : ℝ} (hq : 0 < q) (hL : 0 < L)
    (he : ∀ x, e ≤ E x)
    (hi : Integrable (fun x => H x ^ 2) ν)
    (hb : (∫ x, H x ^ 2 ∂ν) ≤ B*M^2 * exp (C*b/h)) :
    ‖∫ x, exp (-2*(q*c^2)*L*(b/(δ*A))^2 - 2*q*L*(E x - b^2)) * H x^2 ∂ν‖ ≤
      B*M^2 * exp (exponent C q c δ h A L b e) := by
  let w (y : ℝ) := -2*(q*c^2)*L*(b/(δ*A))^2 - 2*q*L*(y - b^2)
  have hn (x : X) : 0 ≤ exp (w (E x)) * H x^2 := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg hn)]
  calc
    _ ≤ ∫ x, exp (w e) * H x^2 ∂ν := by
      apply integral_mono_of_nonneg (Eventually.of_forall hn) (hi.const_mul _)
      refine Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (sq_nonneg _)
      unfold w
      linarith only [mul_le_mul_of_nonneg_left (he x) (show 0 ≤ 2*q*L by positivity)]
    _ ≤ exp (w e) * (B*M^2*exp (C*b/h)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hb (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm,←exp_add]
      unfold w exponent
      congr 2
      ring

/-- Squaring the output from a holomorphic translation estimate. -/
theorem square_translate {u b : ℝ} (hu : 0 ≤ u)
    (hh : u ≤ B*M * exp (C*(b/h))) :
    u^2 ≤ B^2*M^2*exp ((2*C)*b/h) := by
  refine (pow_le_pow_left₀ hu hh 2).trans_eq ?_
  rw [mul_pow,mul_pow,sq (exp _),←exp_add]
  congr 2
  ring

section Integration
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]

/-- The measure of the β strip, in the normalization dβ/h^l, is
exactly a constant times L^l. -/
theorem strip_volume (hd : 0 < δ) (hh : 0 < h) (hL : 0 < L) (ha : A = h*L) :
    μ.real (closedBall 0 (3*δ*A)) / h^Module.finrank ℝ V =
    (3*δ)^Module.finrank ℝ V * μ.real (closedBall 0 1) * L^Module.finrank ℝ V := by
  rw [ha,Measure.addHaar_real_closedBall' μ _ (by positivity),mul_pow,mul_pow,mul_pow]
  field_simp
  ring

/-- Pass from a fixed β estimate to the square of the strip norm.
The threshold in L does not depend on h, A, or M. -/
theorem integrate (hd : 0 < δ) {a r : ℝ} (hr : a < 2*r) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ}, 0 < h → A = h*L →
      ∀ (f : V → ℝ), (∀ β ∈ closedBall (0 : V) (3*δ*A),
        ‖f β‖ ≤ B*M^2*exp (a*L)) →
      (∫ β in closedBall 0 (3*δ*A), f β ∂μ) / h^Module.finrank ℝ V ≤ (M*exp (r*L))^2 := by
  let m := Module.finrank ℝ V
  let D := B*(3*δ)^m*μ.real (closedBall 0 1)
  filter_upwards [absorb m (sub_pos.mpr hr) D,eventually_gt_atTop 0] with L he hL
  intro h A M hh ha f hf
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := μ) (f := f) measure_closedBall_lt_top hf
  have hv := strip_volume μ hd hh hL ha
  calc
    _ ≤ (B*M^2*exp (a*L) * μ.real (closedBall 0 (3*δ*A))) / h^m :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans
        (by rw [← Real.norm_eq_abs]; exact hi)) (by positivity)
    _ = (D*L^m) * (M^2*exp (a*L)) := by
      rw [mul_div_assoc,hv]
      unfold D m
      ring
    _ ≤ exp ((2*r-a)*L)*(M^2*exp (a*L)) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (M*exp (r*L))^2 := by
      rw [mul_pow, sq (exp _), ← exp_add, mul_left_comm, ← exp_add]
      ring_nf

/-- Upper and collar estimates at the manuscript rates. Here f is
the squared norm on a real slice at fixed imaginary translation β.
Taking E = 0 gives the full strip. For the collar, E is a lower
bound for the real quadratic displacement in that slice. -/
theorem strips (hq : 0 < q) (hc : 0 < c) (hd : 0 < δ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (choice : 3*C*δ + 18*q*δ^2*R^2 ≤ rate q c) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M : ℝ}, 0 < h → A = h*L → A ≤ R →
      ∀ (f E : V → ℝ), (∀ β ∈ closedBall (0 : V) (3*δ*A), 0 ≤ E β ∧
        ‖f β‖ ≤ B*M^2*exp (exponent C q c δ h A L ‖β‖ (E β))) →
      let I := (∫ β in closedBall (0 : V) (3*δ*A), f β ∂μ) / h^Module.finrank ℝ V
      I ≤ (M*exp (rate q c*L))^2 ∧
      ((∀ β ∈ closedBall (0 : V) (3*δ*A), E β ≥ (3*c/4)^2 ∨ ‖β‖ ≥ 3*δ*A/4) →
       I ≤ (M*exp (-6*rate q c*L))^2) := by
  have hp := rate_pos hq hc
  have up : rate q c < 2*rate q c := by linarith
  have down : -20*rate q c < 2*(-6*rate q c) := by linarith
  filter_upwards [integrate μ (B := B) hd up,integrate μ (B := B) hd down,
    eventually_gt_atTop 0] with L hu hdw hL
  intro h A M hh ha hr f E hf
  have hs (β : V) (hβ : β ∈ closedBall (0 : V) (3*δ*A)) :=
    slice hq hC hd hh hL ha hr choice (norm_nonneg β)
      (by simpa only [mem_closedBall,dist_zero_right] using hβ) (hf β hβ).1
  refine ⟨hu hh ha f ?_,fun collar => hdw hh ha f ?_⟩
  · intro β hβ
    exact (hf β hβ).2.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (hs β hβ).1) (by positivity))
  · intro β hβ
    exact (hf β hβ).2.trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((hs β hβ).2 (collar β hβ))) (by positivity))

end Integration

/-- On a submean ball of radius h the Gaussian costs at most e.
The required threshold is uniform even as A tends to zero. -/
theorem submean_gaussian (hq : 0 < q) (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A b : ℝ}, 0 < h → A = h*L → 0 ≤ b → b ≤ h →
      b ≤ δ*A ∧ exp (-1) ≤ exp (-(q*c^2)*L*(b/(δ*A))^2) := by
  filter_upwards [eventually_ge_atTop (q*c^2/δ^2),eventually_ge_atTop (1/δ),
    eventually_gt_atTop 0] with L hq' hw hL
  intro h A b hh ha hb hb'
  subst A
  have hb₁ : h ≤ δ*(h*L) := by
    have h₁ := (div_le_iff₀ hd).mp hw
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hh.le]
  refine ⟨hb'.trans hb₁,exp_le_exp.mpr ?_⟩
  have h₂ : b/(δ*(h*L)) ≤ 1/(δ*L) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hb' (show 0 ≤ δ*L by positivity)]
  have h₃ : q*c^2*L*(1/(δ*L))^2 ≤ 1 := by
    rw [div_pow,one_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hq') hL.le]
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  nlinarith only [h₃,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ q*c^2*L by positivity)]

/-- Fixed multiples of a strictly smaller exponential can always be
absorbed in a larger one. -/
theorem margin {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*exp (a*L) ≤ exp (b*L) := by
  filter_upwards [absorb 0 (sub_pos.mpr hab) C] with L he
  rw [pow_zero,mul_one] at he
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- Conversion of the submean and product-rule estimates into the
normalization bound. X is the unweighted core norm, Y the norm of χG,
N the normalization sum. C includes fixed comparison factors. -/
theorem normalization {a : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ {X Y N M : ℝ}, 0 < M → M/2 ≤ X →
      exp (-(a/2)*L)*X ≤ C*Y →
      Y ≤ C*N + C*M*exp (-6*a*L) →
      (0 < N ∧ M*exp (-a*L) ≤ N) := by
  filter_upwards [margin (show -a < -(a/2) by linarith) (4*C^2),
    margin (show -6*a < -(a/2) by linarith) (4*C^2)] with L h₁ h₂
  intro X Y N M hM hx hy hn
  have hm := mul_le_mul_of_nonneg_left hx (exp_pos (-(a/2)*L)).le
  have he := mul_le_mul_of_nonneg_left hn hC.le
  have h₀ : M*exp (-a*L) ≤ N := by
    apply le_of_mul_le_mul_left _ (show 0 < C^2 by positivity)
    nlinarith only [hm,hy,he,mul_le_mul_of_nonneg_left h₁ hM.le,
      mul_le_mul_of_nonneg_left h₂ hM.le]
  exact ⟨lt_of_lt_of_le (by positivity) h₀,h₀⟩

/-- Divide the collar commutator by N. Its exponential rate persists
regardless of the relative sizes of L and log(1/h). -/
theorem normalize_error {a N P t : ℝ} (hN : 0 < N)
    (hb : M*exp (-a*L) ≤ N) (ht : 0 ≤ t)
    (hp : P ≤ t*M*exp (-5*a*L)) : P/N ≤ t*exp (-4*a*L) := by
  rw [div_le_iff₀ hN]
  refine hp.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ t*exp (-4*a*L) by positivity)))
  rw [show -5*a*L = -4*a*L + -a*L by ring, exp_add]
  ring

/-- Numerical contradiction for the normalized residual. -/
theorem threshold {p : ℝ} (hh : 0 < h) (ha : A = h*L) (hL : 5*C^2 < L)
    (hp : 0 ≤ p) (hb : p ≤ C*h) : p^2/(2*h*A) < 1/10 := by
  have hL' : 0 < L := lt_of_le_of_lt (by positivity) hL
  rw [ha,div_lt_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ hp hb 2,
    mul_lt_mul_of_pos_left hL (show 0 < h^2 by positivity)]

end
end OnePatch.Collars

#print axioms OnePatch.Collars.choice
#print axioms OnePatch.Collars.weighted_slice
#print axioms OnePatch.Collars.strips
#print axioms OnePatch.Collars.submean_gaussian
#print axioms OnePatch.Collars.normalization
#print axioms OnePatch.Collars.normalize_error
#print axioms OnePatch.Collars.threshold
