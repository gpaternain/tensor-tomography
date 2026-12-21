import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering angular analyticity from approximants

These statements treat the extraction at the end of Section 3 of
`one_patch_revised.tex`. They abstract the derivative as a closed graph
and the Fourier norms as moments of a positive measure. They do not assert
a construction of the approximants or a Sobolev embedding theorem.
-/

open Real Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace OnePatch.Extraction
noncomputable section

section Binomial

/-- Direct exponential bound for the discarded part of the inverse. -/
theorem binomial_rate {A β d : ℝ} (hA : 0 ≤ A) (hβ : 0 ≤ β) (N : ℕ) :
    (∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => (j : ℝ) < d * N),
      A ^ j * (N.choose j : ℝ)) ≤ exp ((β * d + A * exp (-β)) * N) := by
  let T := Finset.range (N+1)
  let U := T.filter (fun j : ℕ => (j : ℝ) < d * N)
  let q := A * exp (-β)
  have hq : 0 ≤ q := by unfold q; positivity
  have ht (j : ℕ) (hj : j ∈ U) :
      A ^ j ≤ exp (β * d * N) * q ^ j := by
    have h := (Finset.mem_filter.mp hj).2
    have hu : 1 ≤ exp (β * d * N) * exp (-β) ^ j := by
      rw [← exp_nat_mul, ← exp_add]
      apply one_le_exp
      linarith only [mul_le_mul_of_nonneg_left h.le hβ]
    refine (le_mul_of_one_le_right (pow_nonneg hA j) hu).trans ?_
    unfold q
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hs : (∑ j ∈ U, q ^ j * (N.choose j : ℝ)) ≤ (q + 1) ^ N := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by positivity)
  calc
    _ ≤ ∑ j ∈ U, exp (β*d*N) * (q ^ j * (N.choose j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ht j hj) (by positivity)
    _ ≤ exp (β*d*N) * (exp q) ^ N := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hs.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp q) N)) (exp_pos _).le
    _ = _ := by
      rw [← exp_nat_mul, ← exp_add]
      unfold q
      congr 1
      ring

/-- A fixed positive cutoff fraction works for every N and arbitrarily
small exponential loss. -/
theorem binomial_small_loss {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ N : ℕ,
      (∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => (j : ℝ) < d * N),
        A ^ j * (N.choose j : ℝ)) ≤ exp (ε * N) := by
  let β := 2 * A / ε + 1
  have hβ : 0 < β := by unfold β; positivity
  let d := min (ε / (2 * β)) (1 / 4)
  refine ⟨d, by unfold d; positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
  intro N
  refine (binomial_rate (d := d) hA hβ.le N).trans ?_
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h₁ : β * d ≤ ε / 2 := by
    have h := (le_div_iff₀ (by positivity)).mp (show d ≤ ε / (2 * β) from min_le_left _ _)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), show β * d * 2 = d * (2 * β) by ring]
    exact h
  have h₂ : A * exp (-β) ≤ ε / 2 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have he : 2 * A / ε ≤ exp β := by
      refine le_trans ?_ (add_one_le_exp β)
      unfold β
      linarith
    linarith only [(div_le_iff₀ hε).mp he]
  exact (add_le_add h₁ h₂).trans_eq (add_halves ε)

end Binomial

section Factorial

/-- Absorb a polynomial into an exponential, keeping the dependence on j. -/
theorem polynomial_le_factorial {a L x : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hx : 0 ≤ x) (j : ℕ) :
    (L * x) ^ j ≤ (L / a) ^ j * (j.factorial : ℝ) * exp (a * x) := by
  have h := pow_div_factorial_le_exp (a * x) (by positivity) j
  have h' := (div_le_iff₀ (show (0 : ℝ) < j.factorial by positivity)).mp h
  calc
    _ = (L / a) ^ j * (a * x) ^ j := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    _ ≤ (L / a) ^ j * (exp (a * x) * j.factorial) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    _ = _ := by ring

private theorem majorant {a L K x y : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hx : 0 ≤ x) (j : ℕ) :
    K * exp y * (L * x) ^ j ≤
      K * (L / a) ^ j * (j.factorial : ℝ) * exp (y + a * x) := by
  refine (mul_le_mul_of_nonneg_left (polynomial_le_factorial ha hL hx j)
    (show 0 ≤ K * exp y by positivity)).trans ?_
  rw [exp_add]
  exact le_of_eq (by ring)

/-- The actual dyadic subsequence, starting at b(j+1). -/
def index (b j i : ℕ) : ℕ := b * (j + 1) * 2 ^ i

private theorem index_succ (b j i : ℕ) :
    index b j (i+1) = 2 * index b j i := by
  unfold index
  rw [pow_succ]
  ring

private theorem index_ge {b : ℕ} (hb : 0 < b) (j i : ℕ) : i + 1 ≤ index b j i := by
  induction i with
  | zero => simp only [index, pow_zero, mul_one]; exact Nat.succ_le_of_lt (by positivity)
  | succ i ih =>
    rw [index_succ]
    omega

private theorem index_start (b j i : ℕ) : b * (j + 1) ≤ index b j i := by
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [CompleteSpace F]

/-- The graph models a distributional derivative. It may be unbounded.
Convergence of the approximants and of their derivatives identifies the
limit without assuming convergence of the derivatives a priori. -/
theorem factorial_limit {u : E} (v : ℕ → E) (T : ℕ → Set (E × F)) (w : ℕ → ℕ → F)
    (hlim : Tendsto v atTop (𝓝 u)) (hclosed : ∀ j, IsClosed (T j))
    {K L A a : ℝ} (hK : 0 < K) (hL : 0 < L) (hA : 0 ≤ A) (ha : 0 < a)
    {b : ℕ} (hb : 0 < b)
    (hgraph : ∀ j n, b * (j + 1) ≤ n → (v n, w j n) ∈ T j)
    (hinit : ∀ j n, b * (j + 1) ≤ n →
      ‖w j n‖ ≤ K * exp (A * n) * (L * n) ^ j)
    (hinc : ∀ j n, b * (j + 1) ≤ n →
      ‖w j (2*n) - w j n‖ ≤ K * exp (-2*a*n) * (L*n) ^ j) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j : ℕ, ∃ y : F,
      (u, y) ∈ T j ∧ ‖y‖ ≤ C * R ^ j * (j.factorial : ℝ) := by
  let G := exp ((A + a) * b)
  let R := G * (L / a)
  let r := exp (-a)
  have hr : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hG : 1 ≤ G := one_le_exp (by positivity)
  have hR : L / a ≤ R := le_mul_of_one_le_left (by positivity) hG
  have hr' : 0 < 1 - r := by linarith
  have hG' : 0 < G := by unfold G; positivity
  refine ⟨K * G + K / (1 - r), R, by positivity, lt_of_lt_of_le (by positivity) hR, ?_⟩
  intro j
  let f := fun i => w j (index b j i)
  let B := K * R ^ j * (j.factorial : ℝ)
  have hstep (i : ℕ) : dist (f i) (f (i+1)) ≤ B * r ^ i := by
    rw [dist_comm, dist_eq_norm]
    unfold f
    rw [index_succ]
    refine (hinc j _ (index_start b j i)).trans ?_
    refine (majorant ha hL.le hK.le (by positivity) j).trans ?_
    have hi : (i : ℝ) ≤ index b j i := by
      exact_mod_cast (Nat.le_of_succ_le (index_ge hb j i))
    have hratio : exp (-2*a*index b j i + a*index b j i) ≤ r ^ i := by
      unfold r
      rw [← exp_nat_mul, exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hi ha.le]
    have hcoef : K * (L / a) ^ j * (j.factorial : ℝ) ≤ B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hR j) hK.le) (by positivity)
    exact mul_le_mul hcoef hratio (exp_pos _).le (le_trans (by positivity) hcoef)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r B hr hstep)
  refine ⟨y, ?_, ?_⟩
  · have ht : Tendsto (index b j) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_of_succ_le (index_ge hb j i)) tendsto_id
    exact (hclosed j).mem_of_tendsto ((hlim.comp ht).prodMk_nhds hy)
      (Eventually.of_forall fun i => hgraph j _ (index_start b j i))
  have hfirst : ‖f 0‖ ≤ K * G * R ^ j * (j.factorial : ℝ) := by
    refine (hinit j _ (index_start b j 0)).trans ?_
    refine (majorant ha hL.le hK.le (by positivity) j).trans ?_
    have he : exp (A * index b j 0 + a * index b j 0) = G * G ^ j := by
      unfold G
      rw [← exp_nat_mul, ← exp_add]
      congr 1
      simp only [index, pow_zero, mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    unfold R
    rw [mul_pow]
    exact le_of_eq (by ring)
  have hdist := dist_le_of_le_geometric_of_tendsto₀ r B hr hstep hy
  calc
    ‖y‖ ≤ ‖f 0‖ + dist (f 0) y := by
      simpa only [dist_zero_left] using dist_triangle (0 : F) (f 0) y
    _ ≤ K * G * R ^ j * j.factorial + B / (1 - r) := add_le_add hfirst hdist
    _ = _ := by unfold B; ring

end Factorial

section Interpolation

/-- Split the spectral variable w at R. This elementary alternative to
fractional interpolation keeps all orders j ≤ m at the price of a larger
constant raised to j. -/
private theorem spectral_split {w R : ℝ} (hw : 0 ≤ w) (hR : 0 < R)
    {j m : ℕ} (hj : j ≤ m) :
    (w ^ j) ^ 2 ≤ (R ^ j) ^ 2 * (1 + (w ^ m) ^ 2 / (R ^ m) ^ 2) := by
  have hs : ((w / R) ^ j) ^ 2 ≤ 1 + ((w / R) ^ m) ^ 2 := by
    rcases le_total (w / R) 1 with h | h
    · exact (pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) h)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · exact (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h hj) 2).trans
        (le_add_of_nonneg_left zero_le_one)
  rw [div_pow, div_pow, div_pow, div_pow] at hs
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Apply with dμ = |ẑ|² dξ and w the inhomogeneous Sobolev multiplier.
The order m may depend on N. One needs only m ≥ cN for a fixed c > 0
to arrange the condition on B with B independent of N. -/
theorem interpolation (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hwmeas : Measurable w)
    {j m N : ℕ} (hj : j ≤ m) (hN : 0 < N)
    {a A B K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hB : (A + 2*a) * N ≤ B * m)
    (hi₀ : Integrable (fun _ : Ω => (1 : ℝ)) μ)
    (hiₘ : Integrable (fun x => (w x ^ m) ^ 2) μ)
    (h₀ : (∫ _ : Ω, (1 : ℝ) ∂μ) ≤ (K * exp (-2*a*N)) ^ 2)
    (hₘ : (∫ x, (w x ^ m) ^ 2 ∂μ) ≤ (K * exp (A*N) * (L*N) ^ m) ^ 2) :
    Integrable (fun x => (w x ^ j) ^ 2) μ ∧
      (∫ x, (w x ^ j) ^ 2 ∂μ) ≤ (2*K * exp (-2*a*N) * (exp B * L * N) ^ j) ^ 2 := by
  let R := exp B * L * N
  have hR : 0 < R := by unfold R; positivity
  have hu := (hi₀.add (hiₘ.div_const ((R ^ m) ^ 2))).const_mul ((R ^ j) ^ 2)
  have hs := fun x => spectral_split (hw x) hR hj
  have hi : Integrable (fun x => (w x ^ j) ^ 2) μ := by
    apply hu.mono' ((hwmeas.pow_const j).pow_const 2).aestronglyMeasurable
    exact ae_of_all μ fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (w x ^ j))] using hs x
  refine ⟨hi, (integral_mono hi hu hs).trans ?_⟩
  simp only [Pi.add_apply, integral_const_mul, integral_add hi₀
    (hiₘ.div_const ((R ^ m) ^ 2)), integral_div]
  have hexp : exp (A * N) ≤ exp (-2*a*N) * exp B ^ m := by
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    linarith only [hB]
  have htop : (∫ x, (w x ^ m) ^ 2 ∂μ) / (R ^ m) ^ 2 ≤ (K * exp (-2*a*N)) ^ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [← mul_pow]
    refine hₘ.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK.le)
      (show 0 ≤ (L * N) ^ m by positivity)).trans ?_
    unfold R
    rw [mul_pow, mul_pow, mul_pow]
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₀ htop) (sq_nonneg (R ^ j))).trans ?_
  change _ ≤ (2 * K * exp (-2*a*N) * R ^ j) ^ 2
  linarith only [sq_nonneg (K * exp (-2*a*N) * R ^ j)]


/-- Pass from the endpoint Sobolev estimates for the localised differences
to factorial bounds for the derivatives of the limit. The measure μ n carries
the Fourier mass of the nth difference and m n is its top Sobolev order.
The same integer b can encode the lower bound on m n and the threshold
beyond which the estimates hold. -/
theorem factorial_from_moments {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [CompleteSpace F] {u : E}
    (v : ℕ → E) (T : ℕ → Set (E × F)) (w : ℕ → ℕ → F)
    (hlim : Tendsto v atTop (𝓝 u)) (hclosed : ∀ j, IsClosed (T j))
    (μ : ℕ → Measure Ω) (Λ : Ω → ℝ) (hΛ : ∀ x, 0 ≤ Λ x) (hmeas : Measurable Λ)
    {K L A a : ℝ} (hK : 0 < K) (hL : 0 < L) (hA : 0 ≤ A) (ha : 0 < a)
    {b : ℕ} (hb : 0 < b) (m : ℕ → ℕ) (hm : ∀ n ≥ b, n ≤ b * m n)
    (hgraph : ∀ j n, b * (j + 1) ≤ n → (v n, w j n) ∈ T j)
    (hinit : ∀ j n, b * (j + 1) ≤ n →
      ‖w j n‖ ≤ K * exp (A * n) * (L * n) ^ j)
    (hcontrol : ∀ j n, b * (j + 1) ≤ n →
      ‖w j (2*n) - w j n‖ ^ 2 ≤ ∫ x, (Λ x ^ j) ^ 2 ∂(μ n))
    (hi₀ : ∀ n ≥ b, Integrable (fun _ : Ω => (1 : ℝ)) (μ n))
    (hiₘ : ∀ n ≥ b, Integrable (fun x => (Λ x ^ m n) ^ 2) (μ n))
    (h₀ : ∀ n ≥ b, (∫ _ : Ω, (1 : ℝ) ∂(μ n)) ≤ (K * exp (-2*a*n)) ^ 2)
    (hₘ : ∀ n ≥ b, (∫ x, (Λ x ^ m n) ^ 2 ∂(μ n)) ≤
      (K * exp (A*n) * (L*n) ^ m n) ^ 2) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j : ℕ, ∃ y : F,
      (u, y) ∈ T j ∧ ‖y‖ ≤ C * R ^ j * (j.factorial : ℝ) := by
  let B := (A + 2*a) * b
  have hB : 0 ≤ B := by unfold B; positivity
  refine factorial_limit v T w hlim hclosed (K := 2*K) (L := exp B * L)
    (by positivity) (by positivity) hA ha hb hgraph ?_ ?_
  · intro j n hj
    refine (hinit j n hj).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact mul_le_mul_of_nonneg_right (by linarith only [hK]) (exp_pos _).le
    · exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL.le (one_le_exp hB))
          (by positivity)) j
  intro j n hj
  have hn : b ≤ n := (Nat.le_mul_of_pos_right b (Nat.succ_pos j)).trans hj
  have hjm : j ≤ m n := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_left b (Nat.le_succ j)).trans (hj.trans (hm n hn))) hb
  have hs : (A + 2*a) * n ≤ B * m n := by
    unfold B
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm n hn) (by positivity)
  have h := interpolation Λ hΛ hmeas hjm (hb.trans_le hn) hK hL hs
    (hi₀ n hn) (hiₘ n hn) (h₀ n hn) (hₘ n hn)
  exact le_of_sq_le_sq ((hcontrol j n hj).trans h.2) (by positivity)

end Interpolation

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Taylor polynomial through order n evaluated at 1 with moving centre t.
J represents the derivatives divided by the corresponding factorials. -/
private def poly (J : ℕ → ℝ → F) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (n+1), (1 - t) ^ i • J i t

private theorem poly_deriv (J : ℕ → ℝ → F) {t : ℝ}
    (hJ : ∀ n : ℕ, HasDerivAt (J n) (((n+1 : ℕ) : ℝ) • J (n+1) t) t) (n : ℕ) :
    HasDerivAt (poly J n)
      ((1 - t) ^ n • (((n+1 : ℕ) : ℝ) • J (n+1) t)) t := by
  induction n with
  | zero =>
    rw [show poly J 0 = J 0 by funext x; simp [poly]]
    simpa using hJ 0
  | succ n ih =>
    have hd : HasDerivAt (fun s : ℝ => (1 - s) ^ (n+1))
        (-((1 - t) ^ n * ((n+1 : ℕ) : ℝ))) t := by
      convert ((hasDerivAt_id' t).const_sub 1).pow (n+1) using 1
      simp only [Nat.add_sub_cancel]
      ring
    have he : poly J (n+1) = fun s => poly J n s + (1-s) ^ (n+1) • J (n+1) s :=
      funext fun s => Finset.sum_range_succ _ (n+1)
    rw [he]
    convert ih.add (hd.smul (hJ (n+1))) using 1
    simp only [smul_smul, neg_smul]
    abel

/-- A Banach-valued Taylor remainder via cancellation under differentiation.
No Taylor theorem or a priori equality with an infinite series is assumed. -/
theorem taylor_remainder (J : ℕ → ℝ → F) {C r : ℝ}
    (hJ : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (J n) (((n+1 : ℕ) : ℝ) • J (n+1) t) t)
    (hb : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖J n t‖ ≤ C * r ^ n) (n : ℕ) :
    ‖J 0 1 - ∑ i ∈ Finset.range (n+1), J i 0‖ ≤ C * (((n+1 : ℕ) : ℝ) * r ^ (n+1)) := by
  have h₀ : poly J n 0 = ∑ i ∈ Finset.range (n+1), J i 0 := by simp [poly]
  have h₁ : poly J n 1 = J 0 1 := by
    unfold poly
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      simp [zero_pow hi]
  rw [← h₀, ← h₁]
  apply norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (poly_deriv J (fun i => hJ i t ht) n).hasDerivWithinAt)
  intro t ht
  have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hp : (1 - t) ^ n ≤ 1 := pow_le_one₀ ha (sub_le_self _ ht.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg ha n), abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb (n+1) t (Ico_subset_Icc_self ht))
    (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- A factorial majorant for successive derivatives on a real segment
gives convergence of the Taylor series at its far endpoint. -/
theorem taylor_converges (D : ℕ → ℝ → F) {C r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hD : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (D n) (D (n+1) t) t)
    (hb : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖D n t‖ ≤ C * r ^ n * (n.factorial : ℝ)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (i.factorial : ℝ)⁻¹ • D i 0)
      atTop (𝓝 (D 0 1)) := by
  let J : ℕ → ℝ → F := fun i t => (i.factorial : ℝ)⁻¹ • D i t
  have hJ (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (J i) (((i+1 : ℕ) : ℝ) • J (i+1) t) t := by
    unfold J
    rw [smul_smul, Nat.factorial_succ, Nat.cast_mul,
      show ((i+1 : ℕ) : ℝ) * (((i+1 : ℕ) : ℝ) * (i.factorial : ℝ))⁻¹ =
        (i.factorial : ℝ)⁻¹ by field_simp]
    exact (hD i t ht).const_smul _
  have hbound (i : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖J i t‖ ≤ C * r ^ i := by
    unfold J
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_comm]
    exact hb i t ht
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) * r ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one hr hr').const_mul C
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (hlim.comp (tendsto_add_atTop_nat 1))
  intro n
  rw [dist_comm, dist_eq_norm]
  simpa only [J, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul] using
    taylor_remainder J hJ hbound n

end Taylor

section Extension

variable {X Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [SMulCommClass ℂ ℝ F] [CompleteSpace F]

/-- A complex extension on one fixed ball. In the application X parametrises
the real slope patch, ι embeds the increments in its complexification,
P n is the complex multilinear extension of the nth differential at the
centre, and D x n is the nth unnormalised derivative along t ↦ t • ι x.
The target may be the complex L² space in the base variables. -/
theorem analytic_extension (S : Set X) (ι : X → Z) (f : X → F)
    (P : FormalMultilinearSeries ℂ Z F) (D : X → ℕ → ℝ → F)
    {C R : ℝ} (hR : 0 < R)
    (hP : ∀ n, ‖P n‖ ≤ C * R ^ n * (n.factorial : ℝ))
    (h₀ : ∀ x ∈ S, ∀ n, D x n 0 = P n (fun _ => ι x))
    (h₁ : ∀ x ∈ S, D x 0 1 = f x)
    (hD : ∀ x ∈ S, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (D x n) (D x (n+1) t) t)
    (hb : ∀ x ∈ S, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖D x n t‖ ≤ C * (R * ‖ι x‖) ^ n * (n.factorial : ℝ)) :
    ∃ g : Z → F, AnalyticOnNhd ℂ g (Metric.ball 0 R⁻¹) ∧
      ∀ x ∈ S, ‖ι x‖ < R⁻¹ → g (ι x) = f x := by
  let p : FormalMultilinearSeries ℂ Z F := fun n => (n.factorial : ℝ)⁻¹ • P n
  have hp (n : ℕ) : ‖p n‖ ≤ C * R ^ n := by
    refine (ContinuousMultilinearMap.opNorm_smul_le ((n.factorial : ℝ)⁻¹) (P n)).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_comm]
    exact hP n
  have hr : ENNReal.ofReal (R⁻¹) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    rw [Real.coe_toNNReal _ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (hp n) (by positivity)).trans ?_
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR.ne', one_pow, mul_one]
  have hpos : 0 < p.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hr
  have hsub : Metric.ball (0 : Z) R⁻¹ ⊆ EMetric.ball (0 : Z) p.radius := by
    intro z hz
    exact lt_of_lt_of_le (edist_lt_ofReal.mpr (Metric.mem_ball.mp hz)) hr
  refine ⟨p.sum, fun z hz => (p.hasFPowerSeriesOnBall hpos).analyticOnNhd z (hsub hz), ?_⟩
  intro x hx hnorm
  have hlt : R * ‖ι x‖ < 1 := by
    rw [mul_comm, ← lt_div_iff₀ hR, one_div]
    exact hnorm
  have h := taylor_converges (D x) (by positivity) hlt (hD x hx) (hb x hx)
  simp only [h₀ x hx, h₁ x hx] at h
  have hi := (p.hasSum (hsub (show ι x ∈ Metric.ball (0 : Z) R⁻¹ by
    simpa [Metric.mem_ball] using hnorm))).tendsto_sum_nat
  exact tendsto_nhds_unique hi h

end Extension

end
end OnePatch.Extraction
