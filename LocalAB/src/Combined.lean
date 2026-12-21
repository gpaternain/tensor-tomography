import Transverse
import Closure

/-!
# A uniform coercivity bound on a normalized frequency cell

Section 6 of `one_patch_revised.tex`. The input is a set of formal
adjoint relations and estimates on one common invariant domain. The
commutator energy identity, transverse test and coercivity argument
are derived here without an assumed upper bound for ‖Pw‖.

Write L = A/h. The constants in the estimates below have been enlarged
to a common C. A fixed upper bound B on A permits the replacements
h ≤ B/L and hA ≤ B²/L. The fixed error e includes errors from freezing
the coefficients and perturbing the model.
-/

namespace OnePatch.Combined
open scoped RealInnerProductSpace
open Transverse
open Filter
noncomputable section

variable (H ι : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] [DecidableEq ι]

/-- D denotes the conjugated Cauchy–Riemann system, Z the transverse
derivatives, Y the vector D_Y w and J the isometry given by -i in
the complex model. Only the lower side of (6.2) is needed. -/
structure Cell (C δ q : ℝ) where
  h : ℝ
  A : ℝ
  e : ℝ
  w : H
  Y : H
  J : H →ₗᵢ[ℝ] H
  P : Module.End ℝ H
  Ps : Module.End ℝ H
  D : ι → Module.End ℝ H
  Ds : ι → Module.End ℝ H
  Z : ι → Module.End ℝ H
  hh : 0 < h
  ha : 0 < A
  hc : 0 ≤ C
  hd : 0 < δ
  hdq : δ ≤ q
  hq : q ≤ 1 / 100
  small : e ≤ 1 / 200
  adjP : Adj P Ps
  adjD : ∀ j, Adj (D j) (Ds j)
  adjZ : ∀ j, Adj (Z j) (Z j)
  curvature : ∀ k j x, D k (Ds j x) - Ds j (D k x) =
    if k = j then (h * q / (δ ^ 2 * A)) • x else 0
  normalized : ‖w‖ + ‖Y‖ + δ * size (grad Z w) = 1
  form : Closure.Q w Y - (e + C * (h / A)) ≤ ⟪bracket Ps P w, w⟫ / (2 * h * A)
  imaginary : ‖J (P w - Ps w) - (4 * A) • (Y - (2:ℝ) • w)‖ ≤
    2 * A * (2 * (δ * size (grad Z w)) + (e + C * (h / A)))
  transverse : size (error D Ps Z w h) ≤ e + C * (h / A)
  cr : size (grad D w) ≤ C * (h / A)
  matrixCR : size (matrix Z (grad D w)) +
    size (fun p : ι × ι => bracket (D p.2) (Z p.1) w) ≤ C * (h / A)
  sprayZ : size (fun j => bracket P (Z j) w) ≤ C * h

variable {H ι} {C δ q : ℝ}

/-- The commutator is recovered from the adjoint relation alone. -/
theorem energy {P Ps : Module.End ℝ H} (hp : Adj P Ps) (w : H) :
    ⟪bracket Ps P w, w⟫ = ‖P w‖ ^ 2 - ‖Ps w‖ ^ 2 := by
  rw [bracket, inner_sub_left, hp.flip, ← hp (Ps w) w, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

/-- A common coefficient in front of L^(-1/2) after testing. -/
def coeff (n : ℕ) (C δ q : ℝ) :=
  C + δ ^ 2 / q * ((Real.sqrt n) * C + C ^ 2) + δ ^ 4 / (4 * q ^ 2) * C ^ 2

def threshold (n : ℕ) (C δ q : ℝ) :=
  max 100 ((200 * coeff n C δ q) ^ 2)

private theorem scales {h A K : ℝ} (hh : 0 < h) (ha : 0 < A)
    (hL : max 100 ((200 * K) ^ 2) ≤ A / h) :
    100 * h ≤ A ∧ h / A ≤ Real.sqrt (h / A) ∧ K * Real.sqrt (h / A) ≤ 1 / 200 := by
  have hsmall := (le_div_iff₀ hh).mp ((le_max_left _ _).trans hL)
  have hK := (le_div_iff₀ hh).mp ((le_max_right _ _).trans hL)
  refine ⟨hsmall, ?_, ?_⟩
  · have ht : h / A ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
    exact Real.le_sqrt_of_sq_le (by nlinarith [div_pos hh ha])
  · have hs : (K * Real.sqrt (h / A)) ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc]
      apply (div_le_iff₀ ha).mpr
      linarith only [hK]
    nlinarith only [hs]

private theorem loss_sqrt (n : ℕ) {h A e : ℝ} (hh : 0 < h) (ha : 0 < A)
    (hc : 0 ≤ C) (ht : h / A ≤ Real.sqrt (h / A)) (δ q : ℝ) :
    loss h A δ q (e + C * (h / A)) ((Real.sqrt n * C + C ^ 2) * Real.sqrt (h / A))
      (C * (h / A)) ≤ e + coeff n C δ q * Real.sqrt (h / A) := by
  have hm : δ ^ 4 / (4 * q ^ 2) * (A / h) * (C * (h / A)) ^ 2 =
      δ ^ 4 / (4 * q ^ 2) * C ^ 2 * (h / A) := by
    rw [mul_pow C, mul_assoc (δ ^ 4 / (4 * q ^ 2)),
      show A / h * (C ^ 2 * (h / A) ^ 2) = C ^ 2 * (h / A) by field_simp; ring]
    ring
  unfold loss coeff
  rw [hm]
  nlinarith only [mul_le_mul_of_nonneg_left ht hc,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ δ ^ 4 / (4 * q ^ 2) * C ^ 2 by positivity)]

namespace Cell

variable (s : Cell H ι C δ q)

/-- If coercivity were to fail, this weaker control of Pw suffices
to make the test residual divided by h of order L^(-1/2). -/
private theorem residual_small (ht : s.h / s.A ≤ Real.sqrt (s.h / s.A))
    (hp : ‖s.P s.w‖ ^ 2 / (2 * s.h * s.A) < 1 / 10) :
    |residual s.D s.P s.Z s.w| ≤ s.h *
      ((Real.sqrt (Fintype.card ι) * C + C ^ 2) * Real.sqrt (s.h / s.A)) := by
  have hh := s.hh
  have ha := s.ha
  have hc := s.hc
  have hpw : ‖s.P s.w‖ ≤ s.A * Real.sqrt (s.h / s.A) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity),
      show s.A ^ 2 * (s.h / s.A) = s.h * s.A by field_simp; ring]
    nlinarith only [(div_lt_iff₀ (by positivity)).mp hp, mul_pos hh ha]
  have hzd := (le_add_of_nonneg_right (size_nonneg _)).trans s.matrixCR
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hzd
    (Real.sqrt_nonneg (Fintype.card ι))) hpw (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (s.cr.trans (mul_le_mul_of_nonneg_left ht hc)) s.sprayZ
    (size_nonneg _) (by positivity)
  apply (abs_residual_le s.adjZ s.D s.P s.w).trans
  apply (add_le_add h₁ h₂).trans_eq
  field_simp
  ring

/-- Uniform coercivity for one normalized cell. No estimate for Pw is
included in Cell. The gain is needed only in the contrary case. -/
theorem coercive (hL : threshold (Fintype.card ι) C δ q ≤ s.A / s.h) :
    1 / 10 ≤ ‖s.P s.w‖ ^ 2 / (2 * s.h * s.A) := by
  by_contra! hp
  have hh := s.hh
  have ha := s.ha
  have hc := s.hc
  have hd := s.hd
  have hq := hd.trans_le s.hdq
  obtain ⟨hsmall, ht, hK⟩ := scales hh ha hL
  have hz : δ * size (grad s.Z s.w) ≤ 1 := by
    linarith only [s.normalized, norm_nonneg s.w, norm_nonneg s.Y]
  have hm := (matrix_le s.D s.Z s.w).trans s.matrixCR
  have htst := gain hh ha hd s.hdq s.adjD s.adjP s.curvature hz s.transverse
    (s.residual_small ht hp) hm
  have hg := normalized_gain hh ha hq s.hq htst
  have hl := loss_sqrt (e := s.e) (Fintype.card ι) hh ha hc ht δ q
  have hgain : 25 * (δ * size (grad s.Z s.w)) ^ 2 - 1 / 100 ≤
      ‖s.Ps s.w‖ ^ 2 / (2 * s.h * s.A) := by
    linarith only [hg, hl, s.small, hK]
  have hbound : s.e + C * (s.h / s.A) ≤ 1 / 100 := by
    have hck : C ≤ coeff (Fintype.card ι) C δ q := by
      unfold coeff
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    linarith only [s.small, hK, mul_le_mul hck ht (div_pos hh ha).le (hc.trans hck)]
  have hf := s.form
  rw [energy s.adjP, sub_div] at hf
  have hv := s.imaginary
  rw [map_sub] at hv
  apply not_le.mpr hp
  have hco := Closure.coercive s.w s.Y (s.J (s.P s.w)) (s.J (s.Ps s.w))
    (δ * size (grad s.Z s.w)) (1 / 100) s.h s.A hh ha hsmall
    (by norm_num) le_rfl s.normalized
  simp only [LinearIsometry.norm_map] at hco
  refine hco ?_ hgain ?_
  · linarith only [hf, hbound]
  · exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add_left hbound _) (by positivity))

/-- An O(h) residual is impossible once L exceeds a fixed threshold. -/
theorem no_small_residual (R : ℝ)
    (hL : max (threshold (Fintype.card ι) C δ q) (5 * R ^ 2) < s.A / s.h) :
    ¬ ‖s.P s.w‖ ≤ R * s.h := by
  intro hr
  have hh := s.hh
  have ha := s.ha
  have hco := s.coercive ((le_max_left _ _).trans hL.le)
  have hlarge := (lt_div_iff₀ hh).mp ((le_max_right _ _).trans_lt hL)
  nlinarith only [(le_div_iff₀ (by positivity)).mp hco,
    pow_le_pow_left₀ (norm_nonneg _) hr 2, mul_lt_mul_of_pos_right hlarge hh]

end Cell

/-- The cell operators, the input and the fixed part of the error may all
vary with the sequence. The estimates use the same C, δ and q. -/
theorem no_sequence (f : ℕ → Cell H ι C δ q) (R : ℝ)
    (hL : Tendsto (fun i => (f i).A / (f i).h) atTop atTop)
    (hr : ∀ᶠ i in atTop, ‖(f i).P (f i).w‖ ≤ R * (f i).h) : False := by
  have hev := hL.eventually (eventually_gt_atTop
    (max (threshold (Fintype.card ι) C δ q) (5 * R ^ 2)))
  obtain ⟨i, hi, hri⟩ := (hev.and hr).exists
  exact (f i).no_small_residual R hi hri

end
end OnePatch.Combined

#print axioms OnePatch.Combined.energy
#print axioms OnePatch.Combined.Cell.coercive
#print axioms OnePatch.Combined.Cell.no_small_residual
#print axioms OnePatch.Combined.no_sequence
