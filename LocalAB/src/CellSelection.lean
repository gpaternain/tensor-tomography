import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite doubling argument. Use κ = 2^(-j). Each cell has a fixed
measure, and g includes the squared norms of all three components. -/
open Real MeasureTheory
namespace OnePatch.Selection
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def mass (μ : Measure Ω) (g W : Ω → ℝ) (L : ℝ) :=
  Real.sqrt (∫ x, exp (-2*L*W x) * g x ∂μ)

/-- A comparison of the actual weighted integrals. -/
theorem compare_mass (μ : Measure Ω) (g W : Ω → ℝ) {L : ℝ} (hl : 0 ≤ L)
    (hg : ∀ x, 0 ≤ g x) (hw : ∀ x, W x ≤ 4)
    (hi : Integrable (fun x => exp (-2*(2*L)*W x) * g x) μ) :
    mass μ g W L ≤ exp (4*L) * mass μ g W (2*L) := by
  unfold mass
  let G := fun x => exp (-2*(2*L)*W x) * g x
  have h : ∫ x, exp (-2*L*W x) * g x ∂μ ≤ exp (4*L)^2 * ∫ x, G x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x =>
      mul_nonneg (exp_pos _).le (hg x))) (hi.const_mul _)
    refine Filter.Eventually.of_forall (fun x => ?_)
    change exp (-2*L*W x) * g x ≤ exp (4*L)^2 * (exp (-2*(2*L)*W x) * g x)
    rw [← mul_assoc, sq, ← exp_add, ← exp_add]
    apply mul_le_mul_of_nonneg_right _ (hg x)
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (hw x) hl])
  have hh := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le] at hh

/-- Growth from the original exponential type and W ≥ 1/4 on a cell. -/
theorem contour_mass (μ : Measure Ω) (g W : Ω → ℝ) {L T R C : ℝ}
    (hl : 0 ≤ L) (hg : ∀ x, 0 ≤ g x) (hw : ∀ x, 1/4 ≤ W x)
    (hi : Integrable g μ) (ht : Real.sqrt (∫ x, g x ∂μ) ≤ C * exp (2*T*R)) :
    mass μ g W L ≤ C * exp (2*T*R-L/4) := by
  unfold mass
  have h : ∫ x, exp (-2*L*W x) * g x ∂μ ≤ exp (-(L/4))^2 * ∫ x, g x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x =>
      mul_nonneg (exp_pos _).le (hg x))) (hi.const_mul _)
    refine Filter.Eventually.of_forall (fun x => ?_)
    apply mul_le_mul_of_nonneg_right _ (hg x)
    rw [sq, ← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (hw x) hl]
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_)
  rw [sub_eq_add_neg, exp_add]
  ring

variable {ι : Type*} [Nonempty ι]

omit [Nonempty ι] in
def top (C : ℝ) (s : ι → ℝ) : ℝ := max C (⨆ i, s i)

/-- If doubling fails, a near-maximizer must lie in the range where the
scaled PDE estimate applies. -/
theorem select {C T L₀ R₀ : ℝ} (s p L R : ι → ℝ)
    (hc : 0 < C) (ht : 0 ≤ T) (hr : 8*T*R₀ ≤ L₀) (h₀ : 0 ≤ L₀)
    (hp : BddAbove (Set.range p))
    (hcells : ∀ i, s i ≤ C * exp (2*T*R i-L i/4))
    (hcomp : ∀ i, s i ≤ exp (4*L i) * p i)
    (hbad : 2 * exp (4*L₀) * top C p < top C s) :
    ∃ i, top C s / 2 < s i ∧ L₀ < L i ∧ R₀ < R i ∧ L i < 8*T*R i := by
  have hp₀ : C ≤ top C p := le_max_left _ _
  have ha : C < top C s / 2 := by
    have hb := mul_le_mul_of_nonneg_right (one_le_exp (by positivity : 0 ≤ 4*L₀))
      (hc.le.trans hp₀)
    linarith
  have hb : top C s / 2 < ⨆ i, s i := by
    have he : top C s / 2 < top C s := by linarith
    exact (lt_max_iff.mp he).resolve_left (not_lt.mpr ha.le)
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hb
  have hL : L₀ < L i := by
    apply lt_of_not_ge
    intro hh
    have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
    have hh' := (hcomp i).trans ((mul_le_mul_of_nonneg_left
      ((le_ciSup hp i).trans (le_max_right C _)) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right he (hc.le.trans hp₀)))
    change s i ≤ exp (4*L₀) * top C p at hh'
    linarith only [hbad, hi, hh']
  have hu : L i < 8*T*R i := by
    have he : C * 1 < C * exp (2*T*R i-L i/4) := by linarith [hcells i]
    have hpos := Real.one_lt_exp_iff.mp ((mul_lt_mul_left hc).mp he)
    linarith
  refine ⟨i,hi,hL,?_,hu⟩
  apply lt_of_not_ge
  intro h
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 8*T)]

/-- Repeated comparison at κ=2^{-j} gives a polynomial rate on every
frequency interval where κ R² ≤ 1. -/
theorem iterate (M : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ M 0)
    (step : ∀ j, M (j+1) ≤ D * M j) :
    ∃ k : ℕ, ∀ j : ℕ, M j ≤ M 0 * ((2:ℝ)^j)^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 2)
  refine ⟨k, fun j => ?_⟩
  rw [pow_right_comm]
  induction j with
  | zero => simp
  | succ j h =>
    have u := mul_le_mul_of_nonneg_left h hD
    have v := mul_le_mul_of_nonneg_right hk.le
      (show 0 ≤ M 0 * ((2:ℝ)^k)^j by positivity)
    exact (step j).trans (u.trans (v.trans_eq (by rw [pow_succ]; ring)))

theorem dyadic (M : ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D) (hm : 0 ≤ M 0)
    (step : ∀ j, M (j+1) ≤ D * M j) :
    ∃ k : ℕ, ∀ R : ℝ, 1 ≤ R → ∃ j : ℕ,
      R^2 ≤ (2:ℝ)^j ∧ (2:ℝ)^j ≤ 2*R^2 ∧ M j ≤ M 0 * (2*R^2)^k := by
  obtain ⟨k,hk⟩ := iterate M hD hm step
  refine ⟨k, fun R hr => ?_⟩
  obtain ⟨j,h₁,h₂⟩ := exists_nat_pow_near (one_le_pow₀ (n := 2) hr)
    (by norm_num : (1:ℝ) < 2)
  have hu : (2:ℝ)^(j+1) ≤ 2*R^2 := by rw [pow_succ]; linarith
  exact ⟨j+1,h₂.le,hu,(hk _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hu k) hm)⟩

end
end OnePatch.Selection
