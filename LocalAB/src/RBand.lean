import RFilter
import RGaussBare
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open OnePatch.Packets
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem norm_integrable (v : Test E) : Integrable (fun z => ‖rep v z‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_rep v v

theorem norm_squared (v : Test E) : ‖v‖^2 = ∫ z, ‖rep v z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_rep]
  simp_rw [real_inner_self_eq_norm_sq]

theorem band_integrable (v : Test E) (r : ℝ) :
    Integrable (fun z : Phase E => if ‖z.2.2‖ ≤ r then ‖rep v z‖ ^ 2 else 0) :=
  (norm_integrable v).indicator (measurableSet_le
    (measurable_snd.comp measurable_snd).norm (measurable_const (a := r)))

theorem filter_low (u : Test E) :
    (∫ z : Phase E, if ‖z.2.2‖ ≤ 4*s w then
      ‖rep (action w (filterOp E Ψ) u) z‖ ^ 2 else 0) ≤
        (bareConstant w.A)^2 * ‖u‖^2 * (1/16)^w.N := by
  let K := bareConstant w.A * (1/4)^w.N
  have hA : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  have hk : 0 ≤ K := by unfold K bareConstant; positivity
  have h : (bareConstant w.A)^2 * ‖u‖^2 * (1/16)^w.N = K^2 * ‖u‖^2 := by
    unfold K
    rw [mul_pow,← pow_mul,Nat.mul_comm, pow_mul]
    norm_num
    ring
  rw [h,norm_squared,←integral_const_mul]
  apply integral_mono (band_integrable _ _) ((norm_integrable _).const_mul _)
  intro z
  dsimp only
  split
  next hη =>
    rw [filter_acts w u]
    by_cases hz : |z.1| ≤ 1/4
    case neg => rw [rep_zero _ z (le_of_not_ge hz),smul_zero,norm_zero]; simp
    rw [norm_smul,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h' := low_frequency (D := 16) le_rfl hA w.count (time_le z) z.2.2 hη
    rw [spectral,bb_eq w z hz,Real.norm_eq_abs]
    have ha : 0 ≤ W w.N (gap w) (modeAt w z).B := h'.1
    rw [abs_of_nonneg ha]
    exact h'.2
  next => positivity

end
end OnePatch.Angular.Calculus.Realization
