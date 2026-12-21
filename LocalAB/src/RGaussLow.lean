import RGaussSplit
import RGaussParseval

/-! Low-frequency bound for a restricted family applied to a physical f. -/
open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open Leakage
set_option maxHeartbeats 1500000

def lowMass (s : ℝ) (f : E → ℂ) := ∫ x, ‖low s (analysis f) x‖ ^ 2
def fullMass (f : E → ℂ) := ∫ x, ‖analysis f x‖ ^ 2

def leakBudget (S : Set E) (C N s : ℝ) (f : E → ℂ) :=
  (((volume.restrict S).real univ * √(8 * π) ^ finrank ℝ E * √π ^ finrank ℝ E) /
    jac (finrank ℝ E)) ^ 2 *
      (lowMass (4*s) f + exp (-s^2/(N*C)) * fullMass f)

theorem analysis_bound {f : E → ℂ} (hi : Integrable f) (ξ : E) :
    ‖analysis f ξ‖ ≤ ∫ x, ‖f x‖ := by
  apply norm_integral_le_of_norm_le hi.norm
  filter_upwards with x
  rw [norm_mul,phase_norm,one_mul]

theorem sq_analysis_int {f : E → ℂ} (hi : Integrable f) (ha : Integrable (analysis f)) :
    Integrable (fun z => ‖analysis f z‖ ^ 2) := by
  refine (ha.norm.const_mul (∫ x, ‖f x‖)).mono'
    ((analysis_continuous hi).norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (analysis_bound hi z) (norm_nonneg _)

theorem low_mass_const (s c : ℝ) (f : E → ℂ) :
    lowMass s (fun x => (c : ℂ) * f x) = c ^ 2 * lowMass s f := by
  have he (ξ : E) : analysis (fun x => (c : ℂ) * f x) ξ = (c : ℂ) * analysis f ξ := by
    unfold analysis
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)
  unfold lowMass
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold low
  rw [he]
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  · simp

theorem restricted_packet {S : Set E} [IsFiniteMeasure (volume.restrict S)]
    {ψ : E → ℝ} {a : E → E} {C N s : ℝ} (hC : 0 < C) (hN : 0 < N) (hs : 0 ≤ s)
    (hb : Continuous ψ) (ha : Continuous a)
    (hmax : ∀ y x, tangent C (ψ y) (a y) y x ≤ 0)
    {f : E → ℂ} (hc : Continuous f) (hi : Integrable f) (hf : Integrable (analysis f)) :
    lowMass (2*s) (fun x => packetMean S ψ a C N x * f x) ≤ leakBudget S C N s f := by
  have hh := (family_leakage (volume.restrict S) hC hN hs hb ha continuous_id hmax
    (analysis_continuous hi).stronglyMeasurable hf (sq_analysis_int hi hf) (analysis_bound hi)).2
  have hj : Integrable (synthesis (analysis f)) := by
    rw [funext (synthesis_inversion hc hi hf)]
    exact hi.const_mul _
  have he (ξ : E) :
      (∫ y in S, output N C (ψ y) (a y) y (analysis f) ξ) =
      analysis (fun x => (jac (finrank ℝ E) : ℂ) * (packetMean S ψ a C N x * f x)) ξ := by
    refine Eq.trans (family_output_eq (volume.restrict S) hN hb ha continuous_id hmax hj ξ) ?_
    congr 1
    funext x
    rw [synthesis_inversion hc hi hf]
    exact mul_left_comm _ _ _
  change lowMass (2*s) (fun x => packetMean S ψ a C N x * f x) ≤ _
  simp only [id_eq, he] at hh
  change lowMass (2*s) (fun x => (jac (finrank ℝ E) : ℂ) * (packetMean S ψ a C N x * f x))
    ≤ _ at hh
  rw [low_mass_const] at hh
  unfold leakBudget
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (jac_pos _) _),mul_comm]
  exact hh

end
end OnePatch.Packets
