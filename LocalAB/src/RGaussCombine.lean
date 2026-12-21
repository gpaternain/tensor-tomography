import RGaussLow
/-! Summing the restricted families gives the full corrected low-frequency bound. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1600000

theorem low_int {f : E → ℂ} (hi : Integrable f) (s : ℝ) :
    Integrable (fun ξ => ‖low s (analysis f) ξ‖ ^ 2) := by
  have hh := ((analysis_continuous hi).norm.pow 2).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0:E) s)
  have he : (fun ξ => ‖low s (analysis f) ξ‖ ^ 2) =
      (Metric.closedBall (0:E) s).indicator (fun ξ => ‖analysis f ξ‖ ^ 2) := by
    funext ξ
    simp only [low, Set.indicator, Metric.mem_closedBall, dist_zero_right]
    split <;> simp
  rw [he]
  exact hh.integrable_indicator measurableSet_closedBall

theorem low_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (s : ℝ) :
    lowMass s (fun x => f x + g x) ≤ 2 * (lowMass s f + lowMass s g) := by
  have he (ξ : E) : low s (analysis (fun x => f x + g x)) ξ =
      low s (analysis f) ξ + low s (analysis g) ξ := by
    have hi (v : E → ℂ) (h : Integrable v) : Integrable (fun x => phase ξ x * v x) := by
      have hc : Continuous (phase ξ) := by unfold phase; fun_prop
      refine h.mono (hc.aestronglyMeasurable.mul h.1) ?_
      filter_upwards with x
      rw [norm_mul,phase_norm,one_mul]
    unfold low analysis
    split
    · simp only [mul_add, integral_add (hi f hf) (hi g hg)]
    · simp
  unfold lowMass
  rw [← integral_add (low_int hf s) (low_int hg s), ← integral_const_mul]
  refine integral_mono (low_int (hf.add hg) s) (((low_int hf s).add (low_int hg s)).const_mul _)
    (fun ξ => ?_)
  dsimp only
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖low s (analysis f) ξ‖ - ‖low s (analysis g) ξ‖)]

theorem packet_integrable {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    {ψ : E → ℝ} {a : E → E} {C N : ℝ} (hN : 0 < N)
    (hb : Continuous ψ) (ha : Continuous a)
    (hmax : ∀ y x, tangent C (ψ y) (a y) y x ≤ 0)
    {f : E → ℂ} (hi : Integrable f) :
    Integrable (fun x => packetMean S ψ a C N x * f x) := by
  let ν := volume.restrict S
  let F := fun x y => weight N C (ψ y) (a y) y x
  have hj (x y : E) : ‖F x y‖ ≤ 1 := by
    unfold F
    rw [weight, Complex.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le (hmax y x))
  have hc : Continuous (packetMean S ψ a C N) :=
    continuous_of_dominated (F := F) (μ := ν)
      (fun x => (show Continuous (F x) by unfold F weight tangent; fun_prop).aestronglyMeasurable)
      (fun x => Eventually.of_forall (hj x)) (integrable_const 1)
      (Eventually.of_forall fun y => by unfold F weight tangent; fun_prop)
  refine (hi.norm.const_mul (∫ _ : E, (1:ℝ) ∂ν)).mono' (hc.aestronglyMeasurable.mul hi.1) ?_
  filter_upwards with x
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_integral_le_of_norm_le (integrable_const (μ := ν) 1) (Eventually.of_forall (hj x)))
    (norm_nonneg _)

def correctionBudget (S : Set E) (C N s : ℝ) (f : E → ℂ) :=
  2 * ((√N ^ finrank ℝ E)^2 * (4 * leakBudget S C N s f) +
    (exp (-10*N) * √(π/C) ^ finrank ℝ E)^2 * lowMass (2*s) f)

variable {ψ : E → ℝ} {a : E → E} {C M L N : ℝ} (h : SlopeCutoff ψ a C M L)
include h in
theorem SlopeCutoff.corrected_low (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s)
    {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    (he : ∀ y, y ∉ S → ψ y = -10 ∧ a y = 0)
    {f : E → ℂ} (hc : Continuous f) (hi : Integrable f) (hf : Integrable (analysis f)) :
    lowMass (2*s) (corrected ψ a C N f) ≤ correctionBudget S C N s f := by
  let b : E → ℝ := fun _ => -10
  let d : E → E := fun _ => 0
  let u := fun x => packetMean S ψ a C N x * f x
  let v := fun x => packetMean S b d C N x * f x
  have ht (y x : E) : tangent C (b y) (d y) y x ≤ 0 := by
    unfold tangent b d
    rw [inner_zero_left]
    linarith [mul_nonneg h.pos.le (sq_nonneg ‖x-y‖)]
  have hui : Integrable u := packet_integrable hN h.continuous h.continuous_grad
    h.tangent_nonpos hi
  have hvi : Integrable v := packet_integrable hN continuous_const continuous_const ht hi
  have hu : lowMass (2*s) u ≤ leakBudget S C N s f :=
    restricted_packet h.pos hN hs h.continuous h.continuous_grad h.tangent_nonpos hc hi hf
  have hv : lowMass (2*s) v ≤ leakBudget S C N s f :=
    restricted_packet h.pos hN hs continuous_const continuous_const ht hc hi hf
  have hd : lowMass (2*s) (fun x => u x - v x) ≤ 4 * leakBudget S C N s f := by
    have hsum := low_add hui (hvi.const_mul ((-1 : ℝ) : ℂ)) (2*s)
    rw [low_mass_const] at hsum
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg] at hsum
    linarith
  rw [funext (h.split_mean hN he f)]
  refine (low_add ((hui.sub hvi).const_mul _) (hi.const_mul _) (2*s)).trans ?_
  simp only [Pi.sub_apply, low_mass_const]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _)) le_rfl) zero_le_two

end
end OnePatch.Packets
