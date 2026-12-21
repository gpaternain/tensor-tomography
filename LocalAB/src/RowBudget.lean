import PhysicalRows

/-!
Explicit small-parameter estimates for the rows and the differentiated
spray. Only the spray price needs a transverse jet with the inverse
cell width. The row price uses a common bound for the unscaled inputs.
-/
namespace OnePatch.Physical
open Curvature Model Perturbation
noncomputable section

def rowRate (n m : ℕ) (K B : ℝ) :=
  B + m * (B + K * (16*B)) + n * B

def rowFactor (n m : ℕ) (K B : ℝ) := n * rowRate n m K B

theorem count_square (n : ℕ) {x : ℝ} :
    (n : ℝ) * x^2 ≤ ((n : ℝ)*x)^2 := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  cases n with
  | zero => norm_num
  | succ n =>
    have hn : 1 ≤ (↑(n+1:ℕ) : ℝ) := by simp
    rw [sq]
    exact le_mul_of_one_le_left (by positivity) hn

variable {E R ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Op E}
    {h ρ d r B K A A₀ τ η e C : ℝ} {T : Diff M}

theorem price_le (p : Term T h) (hn : p.n ≤ 3) (hc : p.c ≤ K)
    (hp : 0 ≤ ρ) (hr : ρ ≤ r) (hd : d ≤ r) (hb : 0 ≤ B) :
    p.crPrice ρ d B ≤ (B + K * (16*B))*r := by
  have hpow : 2 * (2:ℝ)^p.n ≤ 16 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
      (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  have hx : 2 * (2:ℝ)^p.n * ρ ≤ 16*r :=
    mul_le_mul hpow hr hp (by norm_num)
  have hy := mul_le_mul hc (mul_le_mul_of_nonneg_right hx hb) (by positivity)
    (p.pos.trans hc)
  exact (add_le_add (mul_le_mul_of_nonneg_right hd hb) hy).trans_eq (by ring)

variable [Fintype κ] {z : κ → Term T h}

theorem price_sum (n : ℕ) {d : κ → ℝ}
    (hn : ∀ i, (z i).n ≤ 3) (hc : ∀ i, (z i).c ≤ K)
    (hp : 0 ≤ ρ) (hr : ρ ≤ r) (hd : ∀ i, d i ≤ r) (hb : 0 ≤ B) :
    rowPrice n z ρ B d ≤ rowRate n (Fintype.card κ) K B * r := by
  have hs : (∑ i, (z i).crPrice ρ (d i) B) ≤
      (Fintype.card κ : ℝ) * ((B + K*(16*B))*r) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        price_le (z i) (hn i) (hc i) hp hr (hd i) hb)
  have hj := mul_le_mul_of_nonneg_right hr hb
  exact (add_le_add (add_le_add hj hs) (mul_le_mul_of_nonneg_left hj
    (Nat.cast_nonneg (α := ℝ) n))).trans_eq (by unfold rowRate; ring)

theorem price_pos (n : ℕ) {d : κ → ℝ}
    (hp : 0 ≤ ρ) (hd : ∀ i, 0 ≤ d i) (hb : 0 ≤ B) :
    0 ≤ rowPrice n z ρ B d := by
  unfold rowPrice
  refine add_nonneg (add_nonneg (by positivity) (Finset.sum_nonneg ?_)) (by positivity)
  intro i _
  have hc := (z i).pos
  have hdi := hd i
  unfold Term.crPrice
  positivity

variable [Fintype ι]

theorem row_sum {d : ι → κ → ℝ}
    (hn : ∀ i, (z i).n ≤ 3) (hc : ∀ i, (z i).c ≤ K)
    (hp : 0 ≤ ρ) (hr : ρ ≤ r)
    (hd : ∀ k i, d k i ≤ r) (hd' : ∀ k i, 0 ≤ d k i) (hb : 0 ≤ B) :
    (∑ k, rowPrice (Fintype.card ι) z ρ B (d k) ^ 2) ≤
      (rowFactor (Fintype.card ι) (Fintype.card κ) K B * r)^2 := by
  have he : (∑ k, rowPrice (Fintype.card ι) z ρ B (d k) ^ 2) ≤
      (Fintype.card ι : ℝ) * (rowRate (Fintype.card ι) (Fintype.card κ) K B * r)^2 := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
        pow_le_pow_left₀ (price_pos _ hp (hd' k) hb)
          (price_sum (Fintype.card ι) hn hc hp hr (hd k) hb) 2)
  exact (he.trans (count_square _)).trans_eq (by unfold rowFactor; ring)

theorem scaled_row {F : ℝ} (hf : 0 ≤ F) (hh : 0 ≤ h)
    (ha : 0 < A) (ha' : A ≤ A₀) (ht : 0 ≤ τ)
    (he : F*(A₀*τ+η) ≤ e) (hC : F*A₀ ≤ C) :
    F*(A*τ+η+h) ≤ e + C*(h/A) := by
  rw [mul_add]
  refine add_le_add ((mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_right ha' ht) η) hf).trans he) ?_
  rw [← mul_div_assoc, le_div_iff₀ ha]
  exact (show F*h*A = F*A*h by ring).trans_le
    (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ha' hf).trans hC) hh)

theorem row_budget {d : ι → κ → ℝ}
    (hn : ∀ i, (z i).n ≤ 3) (hc : ∀ i, (z i).c ≤ K)
    (hp : 0 ≤ ρ) (hr : ρ ≤ A*τ)
    (hd : ∀ k i, d k i ≤ A*τ+η+h) (hd' : ∀ k i, 0 ≤ d k i) (hb : 0 ≤ B)
    (hk : 0 ≤ K) (hh : 0 ≤ h) (ha : 0 < A) (ha' : A ≤ A₀) (ht : 0 ≤ τ) (hη : 0 ≤ η)
    (he : rowFactor (Fintype.card ι) (Fintype.card κ) K B * (A₀*τ+η) ≤ e)
    (hC : rowFactor (Fintype.card ι) (Fintype.card κ) K B * A₀ ≤ C) :
    (∑ k, rowPrice (Fintype.card ι) z ρ B (d k) ^ 2) ≤ (e + C * (h/A))^2 := by
  have hρ : ρ ≤ A*τ+η+h := by linarith only [hr,hη,hh]
  have hf : 0 ≤ rowFactor (Fintype.card ι) (Fintype.card κ) K B := by
    unfold rowFactor rowRate
    positivity
  exact (row_sum hn hc hp hρ hd hd' hb).trans
    (pow_le_pow_left₀ (by positivity) (scaled_row hf hh ha ha' ht he hC) _)

omit [Fintype ι] in
theorem z_budget (n : ℕ) (hc : ∀ i, (z i).c ≤ K) (hb : 0 ≤ B)
    (hC : (n:ℝ)*((Fintype.card κ : ℝ)*(K*B)) ≤ C) :
    (n:ℝ) * (mass z B)^2 ≤ C^2 := by
  have hp : 0 ≤ mass z B := Finset.sum_nonneg fun i _ => mul_nonneg (z i).pos hb
  have he : mass z B ≤ (Fintype.card κ : ℝ) * (K*B) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mass] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_right (hc i) hb)
  exact (count_square n).trans (pow_le_pow_left₀ (by positivity)
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ))).trans hC) _)

end
end OnePatch.Physical
