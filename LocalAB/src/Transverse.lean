import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The transverse adjoint test in Section 6 of one_patch_revised

Take H to be a common invariant domain with its real inner product
(the real part of the complex L² pairing in the application).
No completeness or operator bounds are required. The commutators of
the concrete differential operators and their error estimates are inputs.
-/

open scoped RealInnerProductSpace
open Finset

namespace OnePatch.Transverse

noncomputable section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Formal adjoints on the common domain. -/
def Adj (D Ds : Module.End ℝ H) : Prop := ∀ x y, ⟪x, Ds y⟫ = ⟪D x, y⟫

theorem Adj.flip {D Ds : Module.End ℝ H} (h : Adj D Ds) (x y : H) :
    ⟪Ds x, y⟫ = ⟪x, D y⟫ := by
  rw [real_inner_comm, h, real_inner_comm]

variable [Fintype ι]

/-- Hilbert direct-sum norm, also used with the index set ι × ι. -/
def size (v : ι → H) : ℝ := Real.sqrt (∑ j, ‖v j‖ ^ 2)

def pairing (v u : ι → H) : ℝ := ∑ j, ⟪v j, u j⟫

omit [InnerProductSpace ℝ H] in
theorem size_nonneg (v : ι → H) : 0 ≤ size v := Real.sqrt_nonneg _

omit [InnerProductSpace ℝ H] in
theorem size_sq (v : ι → H) : size v ^ 2 = ∑ j, ‖v j‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem abs_pairing_le (v u : ι → H) : |pairing v u| ≤ size v * size u := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => abs_real_inner_le_norm (v i) (u i)).trans
  exact Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖v i‖) (fun i => ‖u i‖)

theorem size_add_le (v u : ι → H) : size (v + u) ≤ size v + size u := by
  have h := (le_abs_self _).trans (abs_pairing_le v u)
  apply (sq_le_sq₀ (size_nonneg _) (add_nonneg (size_nonneg _) (size_nonneg _))).mp
  rw [size_sq, add_sq, size_sq, size_sq]
  simp only [Pi.add_apply, norm_add_sq_real, sum_add_distrib, ← mul_sum]
  unfold pairing at h
  linarith

/-- The scalar test function ∑ j, 𝒟ⱼ* vⱼ. -/
def test (Ds : ι → Module.End ℝ H) (v : ι → H) : H := ∑ j, Ds j (v j)

/-- The entire matrix with entries 𝒟ₖ vⱼ. -/
def matrix (D : ι → Module.End ℝ H) (v : ι → H) (p : ι × ι) : H := D p.2 (v p.1)

def mixed (m : ι × ι → H) : ℝ := pairing m (m ∘ Prod.swap)

omit [InnerProductSpace ℝ H] in
theorem size_swap (m : ι × ι → H) : size (m ∘ Prod.swap) = size m := by
  unfold size
  congr 1
  exact Equiv.sum_comp (Equiv.prodComm ι ι) (fun p => ‖m p‖ ^ 2)

theorem abs_mixed_le (m : ι × ι → H) : |mixed m| ≤ size m ^ 2 := by
  simpa only [size_swap, sq] using abs_pairing_le m (m ∘ Prod.swap)

variable {D Ds : ι → Module.End ℝ H}

/-- The matrix identity (6.5). The Kronecker term contributes exactly
one copy of c times the squared norm, independently of the index set. -/
theorem matrix_square [DecidableEq ι] {c : ℝ} (hadj : ∀ j, Adj (D j) (Ds j))
    (hcomm : ∀ k j x, D k (Ds j x) - Ds j (D k x) = if k = j then c • x else 0)
    (v : ι → H) :
    ‖test Ds v‖ ^ 2 = c * size v ^ 2 + mixed (matrix D v) := by
  have entry (j k : ι) :
      ⟪Ds j (v j), Ds k (v k)⟫ =
        (if k = j then c * ‖v j‖ ^ 2 else 0) + ⟪D k (v j), D j (v k)⟫ := by
    rw [hadj k, sub_eq_iff_eq_add.mp (hcomm k j (v j)), inner_add_left, (hadj j).flip]
    by_cases he : k = j
    · simp [he, real_inner_smul_left, real_inner_self_eq_norm_sq]
    · simp [he]
  rw [← real_inner_self_eq_norm_sq, test, sum_inner, size_sq, mixed, pairing,
      Fintype.sum_prod_type]
  simp only [inner_sum, entry, sum_add_distrib, matrix, Function.comp_apply, Prod.swap_prod_mk]
  simp [mul_sum]

def grad (Z : ι → Module.End ℝ H) (w : H) (j : ι) : H := Z j w

def bracket (X Y : Module.End ℝ H) (w : H) : H := X (Y w) - Y (X w)

def error (D : ι → Module.End ℝ H) (Ps : Module.End ℝ H)
    (Z : ι → Module.End ℝ H) (w : H) (h : ℝ) (j : ι) : H :=
  h⁻¹ • bracket (D j) Ps w - Z j w

def residual (D : ι → Module.End ℝ H) (P : Module.End ℝ H)
    (Z : ι → Module.End ℝ H) (w : H) : ℝ :=
  pairing (grad D w) (fun j => P (Z j w))

variable {P Ps : Module.End ℝ H} {Z : ι → Module.End ℝ H} {h : ℝ}

/-- Commute 𝒟ₖ across the transverse derivative. -/
theorem matrix_le (D Z : ι → Module.End ℝ H) (w : H) :
    size (matrix D (grad Z w)) ≤ size (matrix Z (grad D w)) +
      size (fun p : ι × ι => bracket (D p.2) (Z p.1) w) := by
  have he : matrix D (grad Z w) =
      matrix Z (grad D w) ∘ Prod.swap + (fun p : ι × ι => bracket (D p.2) (Z p.1) w) := by
    ext p
    simp [matrix, grad, bracket]
  rw [he]
  exact (size_add_le _ _).trans_eq (by rw [size_swap])

omit [InnerProductSpace ℝ H] in
/-- The dimension factor in the trace estimate will only multiply a residual. -/
theorem trace_le (m : ι × ι → H) :
    ‖∑ j, m (j, j)‖ ≤ Real.sqrt (Fintype.card ι) * size m := by
  have hd : size (fun j => m (j, j)) ≤ size m := by
    apply (sq_le_sq₀ (size_nonneg _) (size_nonneg _)).mp
    rw [size_sq, size_sq, Fintype.sum_prod_type]
    exact sum_le_sum fun j _ => single_le_sum (f := fun k => ‖m (j, k)‖ ^ 2)
      (fun k _ => sq_nonneg _) (mem_univ j)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
  simpa [size] using Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => 1) (fun i => ‖m (i, i)‖)

/-- Move Zⱼ off Pw before applying Cauchy–Schwarz. -/
theorem residual_eq (hZ : ∀ j, Adj (Z j) (Z j)) (D : ι → Module.End ℝ H)
    (P : Module.End ℝ H) (w : H) :
    residual D P Z w = ⟪∑ j, Z j (D j w), P w⟫ +
      pairing (grad D w) (fun j => bracket P (Z j) w) := by
  rw [residual, pairing, pairing, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [grad, bracket, inner_sub_right]
  rw [hZ j]
  ring

theorem abs_residual_le (hZ : ∀ j, Adj (Z j) (Z j)) (D : ι → Module.End ℝ H)
    (P : Module.End ℝ H) (w : H) :
    |residual D P Z w| ≤ Real.sqrt (Fintype.card ι) * size (matrix Z (grad D w)) * ‖P w‖ +
      size (grad D w) * size (fun j => bracket P (Z j) w) := by
  rw [residual_eq hZ]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_pairing_le _ _)
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_right (trace_le (matrix Z (grad D w))) (norm_nonneg _)

/-- The linear term in the test square, with the scaled commutator error (6.4). -/
theorem test_pairing (hadj : ∀ j, Adj (D j) (Ds j)) (hp : Adj P Ps) (hh : 0 < h)
    (Z : ι → Module.End ℝ H) (w : H) :
    ⟪Ps w, test Ds (grad Z w)⟫ = h * size (grad Z w) ^ 2 +
      h * pairing (error D Ps Z w h) (grad Z w) + residual D P Z w := by
  rw [test, inner_sum, size_sq, residual, pairing, pairing, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hadj j]
  simp only [grad, error, bracket, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hp.flip]
  field_simp

theorem test_inequality (a b : H) (t : ℝ) :
    2 * t * ⟪a, b⟫ - t ^ 2 * ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have hs := sq_nonneg ‖a - t • b‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  linarith

/-- Total loss in the gain after division by hA. The three inputs bound
the scaled commutator, the residual divided by h, and the full matrix norm. -/
def loss (h A δ q E r M : ℝ) :=
  E + δ ^ 2 / q * r + δ ^ 4 / (4 * q ^ 2) * (A / h) * M ^ 2

private theorem scalar_gain {A δ q z E r M α β γ : ℝ}
    (hh : 0 < h) (ha : 0 < A) (hd : 0 < δ) (hdq : δ ≤ q)
    (hz : δ * z ≤ 1) (he : 0 ≤ E)
    (hα : -(E * z) ≤ α) (hβ : -(h * r) ≤ β) (hγ : γ ≤ M ^ 2) :
    h * A * (3 / (4 * q) * (δ * z) ^ 2 - loss h A δ q E r M) ≤
      2 * (δ ^ 2 * A / (2 * q)) * (h * z ^ 2 + h * α + β) -
        (δ ^ 2 * A / (2 * q)) ^ 2 * (h * q / (δ ^ 2 * A) * z ^ 2 + γ) := by
  have hq := hd.trans_le hdq
  have hw : δ ^ 2 * z ≤ q := by
    rw [sq, mul_assoc]
    exact (mul_le_of_le_one_right hd.le hz).trans hdq
  have he' : δ ^ 2 / q * (E * z) ≤ E := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq]
    nlinarith only [mul_le_mul_of_nonneg_left hw he]
  calc
    _ ≤ h * A * (3 / (4 * q) * (δ * z) ^ 2 -
          loss h A δ q (δ ^ 2 / q * (E * z)) r M) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      exact add_le_add_right (add_le_add_right he' _) _
    _ = 2 * (δ ^ 2 * A / (2 * q)) * (h * z ^ 2 + h * -(E * z) + -(h * r)) -
          (δ ^ 2 * A / (2 * q)) ^ 2 * (h * q / (δ ^ 2 * A) * z ^ 2 + M ^ 2) := by
      unfold loss
      field_simp
      ring
    _ ≤ _ := by
      apply sub_le_sub
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hα hh.le) _) hβ
      · exact mul_le_mul_of_nonneg_left (add_le_add_left hγ _) (sq_nonneg _)

/-- The finite version of (6.6), retaining the coefficient 3/(4q). -/
theorem gain [DecidableEq ι] {A δ q E r M : ℝ} {w : H}
    (hh : 0 < h) (ha : 0 < A) (hd : 0 < δ) (hdq : δ ≤ q)
    (hadj : ∀ j, Adj (D j) (Ds j)) (hp : Adj P Ps)
    (hcomm : ∀ k j x, D k (Ds j x) - Ds j (D k x) =
      if k = j then (h * q / (δ ^ 2 * A)) • x else 0)
    (hz : δ * size (grad Z w) ≤ 1)
    (he : size (error D Ps Z w h) ≤ E)
    (hr : |residual D P Z w| ≤ h * r)
    (hm : size (matrix D (grad Z w)) ≤ M) :
    h * A * (3 / (4 * q) * (δ * size (grad Z w)) ^ 2 - loss h A δ q E r M) ≤
      ‖Ps w‖ ^ 2 := by
  have hα := (abs_pairing_le (error D Ps Z w h) (grad Z w)).trans
    (mul_le_mul_of_nonneg_right he (size_nonneg _))
  have hγ := (le_abs_self _).trans ((abs_mixed_le (matrix D (grad Z w))).trans
    (pow_le_pow_left₀ (size_nonneg _) hm 2))
  apply le_trans _ (test_inequality (Ps w) (test Ds (grad Z w)) (δ ^ 2 * A / (2 * q)))
  rw [test_pairing hadj hp hh, matrix_square hadj hcomm]
  exact scalar_gain hh ha hd hdq hz ((size_nonneg _).trans he) (abs_le.mp hα).1
    (abs_le.mp hr).1 hγ

/-- A coefficient depending only on the fixed upper bound B for A, the
common constant C in the analytic estimates, δ, q and the dimension n. -/
def remainderCoeff (n : ℕ) (B C δ q : ℝ) :=
  C * B + δ ^ 2 / q * ((Real.sqrt n + 1) * C ^ 2) +
    δ ^ 4 / (4 * q ^ 2) * (C * (1 + B ^ 2)) ^ 2

private theorem loss_le (n : ℕ) {A B C : ℝ} (hh : 0 < h) (ha : 0 < A)
    (hab : A ≤ B) (hc : 0 ≤ C) (δ q E ε : ℝ) :
    loss h A δ q (E + C * (ε + h)) ((Real.sqrt n + 1) * C ^ 2 * (h / A))
      (C * (1 + B ^ 2) * (h / A)) ≤
    E + C * ε + remainderCoeff n B C δ q * (h / A) := by
  have he : E + C * (ε + h) ≤ E + C * ε + C * B * (h / A) := by
    have hs := mul_le_mul_of_nonneg_left hab (mul_nonneg hc hh.le)
    field_simp
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hs]
  unfold loss
  apply (add_le_add_right (add_le_add_right he _) _).trans_eq
  unfold remainderCoeff
  rw [mul_pow (C * (1 + B ^ 2)) (h / A),
    show ∀ x y : ℝ, x * (A / h) * (y * (h / A) ^ 2) = x * y * (h / A) by
      intro x y
      field_simp
      ring]
  ring

/-- Apply the formal test with all its residuals estimated from primitive
norm bounds. Here E stands for the uniform perturbation C'ρ in (6.4),
ε for the spray error and h/A for 1/L. No lower bound on A is needed. -/
theorem gain_from_bounds [DecidableEq ι] {A B C δ q E ε : ℝ} {w : H}
    (hh : 0 < h) (ha : 0 < A) (hab : A ≤ B) (hc : 0 ≤ C) (hd : 0 < δ) (hdq : δ ≤ q)
    (hadj : ∀ j, Adj (D j) (Ds j)) (hp : Adj P Ps) (hZ : ∀ j, Adj (Z j) (Z j))
    (hcomm : ∀ k j x, D k (Ds j x) - Ds j (D k x) =
      if k = j then (h * q / (δ ^ 2 * A)) • x else 0)
    (hz : δ * size (grad Z w) ≤ 1)
    (he : size (error D Ps Z w h) ≤ E + C * (ε + h))
    (hpw : ‖P w‖ ≤ C * h)
    (hdw : size (grad D w) ≤ C * (h / A))
    (hzd : size (matrix Z (grad D w)) ≤ C * (h / A))
    (hdz : size (fun p : ι × ι => bracket (D p.2) (Z p.1) w) ≤ C * h * A)
    (hpz : size (fun j => bracket P (Z j) w) ≤ C * h) :
    h * A * (3 / (4 * q) * (δ * size (grad Z w)) ^ 2 -
      (E + C * ε + remainderCoeff (Fintype.card ι) B C δ q * (h / A))) ≤ ‖Ps w‖ ^ 2 := by
  have hr : |residual D P Z w| ≤
      h * ((Real.sqrt (Fintype.card ι) + 1) * C ^ 2 * (h / A)) := by
    apply (abs_residual_le hZ D P w).trans
    have hr₁ := mul_le_mul (mul_le_mul_of_nonneg_left hzd
      (Real.sqrt_nonneg (Fintype.card ι))) hpw (norm_nonneg _) (by positivity)
    have hr₂ := mul_le_mul hdw hpz (size_nonneg _) (by positivity)
    exact (add_le_add hr₁ hr₂).trans_eq (by ring)
  have hm : size (matrix D (grad Z w)) ≤ C * (1 + B ^ 2) * (h / A) := by
    apply ((matrix_le D Z w).trans (add_le_add hzd hdz)).trans
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2)
      (mul_nonneg hc hh.le)
    field_simp
    apply div_le_div_of_nonneg_right _ ha.le
    nlinarith only [hs]
  apply le_trans _ (gain hh ha hd hdq hadj hp hcomm hz he hr hm)
  apply mul_le_mul_of_nonneg_left _ (mul_pos hh ha).le
  exact sub_le_sub_left (loss_le _ hh ha hab hc δ q E ε) _

/-- A convenient lower bound for the final normalized contradiction. -/
theorem normalized_gain {z q e h A b : ℝ} (hh : 0 < h) (ha : 0 < A) (hq : 0 < q)
    (hq' : q ≤ 1 / 100) (hb : h * A * (3 / (4 * q) * z ^ 2 - e) ≤ b) :
    25 * z ^ 2 - e / 2 ≤ b / (2 * h * A) := by
  have hc : 50 ≤ 3 / (4 * q) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans _ hb
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sq_nonneg z))
    (mul_pos hh ha).le]

end
end OnePatch.Transverse

#print axioms OnePatch.Transverse.matrix_square
#print axioms OnePatch.Transverse.abs_mixed_le
#print axioms OnePatch.Transverse.matrix_le
#print axioms OnePatch.Transverse.abs_residual_le
#print axioms OnePatch.Transverse.test_pairing
#print axioms OnePatch.Transverse.test_inequality
#print axioms OnePatch.Transverse.gain
#print axioms OnePatch.Transverse.gain_from_bounds
#print axioms OnePatch.Transverse.normalized_gain
