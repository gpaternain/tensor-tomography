import RGaussEstimate
/-! Parameter integration with the exact low-frequency integrand, and the
coefficient required in the ordered decay theorem. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1800000

theorem inputCost_nonneg (S : Set E) (C M N : ℝ) :
    0 ≤ inputCost S C M N := by
  unfold inputCost amp
  positivity

variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)
include h in
theorem SlopeCutoff.main_L1 (hN : 0 < N) {s : ℝ} (hs : 0 < s)
    {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    (he : ∀ y, y ∉ S → ψ y = -10 ∧ a y = 0)
    {K : E → ℂ} (hk : CutKernel K)
    {f : E → ℂ} (hc : Continuous f) (hi : Integrable f) (hf : Integrable (analysis f))
    {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    lowMass s (attenuate ψ N f) ≤
      inputCost S C M N * (lowMass (4*s) f + exp (-s^2/(N*C)) * fullMass f) +
      loss K C M L s * ∫ x, ‖attenuate ψ N f x‖ ^ 2 := by
  have hv : Continuous (attenuate ψ N f) :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul h.continuous).rexp)).mul hc
  have hp (x : E) : ‖attenuate ψ N f x‖ ≤ ‖f x‖ := by
    rw [attenuate, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le (h.nonpos x)))
  have hvi := hi.mono hv.aestronglyMeasurable (Eventually.of_forall hp)
  have hvb (x : E) := (hp x).trans (hb x)
  have hv₂ : Integrable (fun x => ‖attenuate ψ N f x‖^2) := by
    refine (hvi.norm.const_mul B).mono' (hv.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hvb x) (norm_nonneg _)
  have hh := h.remove hN hs hk hv hvi hv₂ hvb
  refine hh.trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.corrected_low hN hs.le he hc hi hf)
    (by unfold amp; positivity : 0 ≤ amp (finrank ℝ E) C M)).trans ?_
  exact correction_cost hN hs hi

def band (s : ℝ) (f : E → ℂ) (ξ : E) :=
  if ‖ξ‖ ≤ s then ‖analysis f ξ‖ ^ 2 else 0

theorem band_eq (s : ℝ) (f : E → ℂ) :
    (∫ ξ, band s f ξ) = lowMass s f := by
  unfold lowMass
  apply integral_congr_ae
  filter_upwards with ξ
  unfold band low
  split <;> simp

variable {Y : Type*} [MeasurableSpace Y]

theorem integrated (μ : Measure Y) [SFinite μ] {s : ℝ} (hN : 0 < N) (hs : 0 < s)
    {S : Set E} [IsFiniteMeasure (volume.restrict S)] {K : E → ℂ} (hk : CutKernel K)
    {p : Y → E → ℝ} {g : Y → E → E} {f : Y → E → ℂ}
    (hd : ∀ y, SlopeCutoff (p y) (g y) C M L)
    (he : ∀ y z, z ∉ S → p y z = -10 ∧ g y z = 0)
    (hc : ∀ y, Continuous (f y)) (hi : ∀ y, Integrable (f y))
    (hf : ∀ y, Integrable (analysis (f y))) (hb : ∀ y, ∃ B, ∀ x, ‖f y x‖ ≤ B)
    (hl : Integrable (fun y => lowMass (4*s) (f y)) μ)
    (hm : Integrable (fun y => fullMass (f y)) μ)
    (hv : Integrable (fun z : Y × E => ‖attenuate (p z.1) N (f z.1) z.2‖^2) (μ.prod volume))
    (ht : Integrable (fun z : Y × E => band s (attenuate (p z.1) N (f z.1)) z.2)
      (μ.prod volume)) :
    (∫ z : Y × E, band s (attenuate (p z.1) N (f z.1)) z.2 ∂μ.prod volume) ≤
      inputCost S C M N * ((∫ y, lowMass (4*s) (f y) ∂μ) +
        exp (-s^2/(N*C)) * ∫ y, fullMass (f y) ∂μ) +
      loss K C M L s * ∫ z : Y × E, ‖attenuate (p z.1) N (f z.1) z.2‖^2 ∂μ.prod volume := by
  rw [integral_prod _ ht, integral_prod _ hv]
  have ha := (hl.add (hm.const_mul (exp (-s^2/(N*C))))).const_mul (inputCost S C M N)
  have hz := hv.integral_prod_left.const_mul (loss K C M L s)
  refine (integral_mono ht.integral_prod_left (ha.add hz) (fun y => ?_)).trans_eq ?_
  · dsimp only
    rw [band_eq]
    obtain ⟨B,hB⟩ := hb y
    exact (hd y).main_L1 hN hs (he y) hk (hc y) (hi y) (hf y) hB
  · rw [integral_add' ha hz, integral_const_mul, integral_const_mul, integral_add' hl (hm.const_mul _),
      integral_const_mul]

end
end OnePatch.Packets
