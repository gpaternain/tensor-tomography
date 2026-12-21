import PairBound
import Window
namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
  {ν : Measure ℝ} (d : Gaussian.Data (E →ᵇ ℂ) ν T)
  {k : ℕ} (ht : 0 < T) (ho : m O < ⊤)
  (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))

def winPair (d : Gaussian.Data (E →ᵇ ℂ) ν T) (f : E × ℝ → ℂ)
    (i n : ℕ) (p : E × ℝ) := (deriv^[i] (window n)) p.2 * onTest d f p

include ht ho hw

theorem win_int (hf : Transport.Test (O ×ˢ univ) f) (i n : ℕ) :
    Integrable (winPair d f i n) ((m.restrict O).prod volume) := by
  have hi := tested_int m d ht ho hw hf
  obtain ⟨C,_,u⟩ := window_bound i
  have hc : Continuous (deriv^[i] (window n)) := by
    rw [← iteratedDeriv_eq_iterate]
    exact (contDiff_infty.mp (window_smooth n) i).continuous_iteratedDeriv i le_rfl
  apply (hi.norm.const_mul C).mono'
    ((hc.comp continuous_snd).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact Eventually.of_forall fun p => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (u n _) (norm_nonneg _))

theorem win_limit (hf : Transport.Test (O ×ˢ univ) f) (i : ℕ) :
    Tendsto (fun n => ∫ p, winPair d f i n p ∂((m.restrict O).prod volume)) atTop
      (𝓝 ((if i = 0 then 1 else 0 : ℂ) * inverseTest m O d f)) := by
  obtain ⟨C,_,u⟩ := window_bound i
  have hi := tested_int m d ht ho hw hf
  rw [inverseTest,← integral_prod _ hi,← integral_const_mul]
  apply tendsto_integral_of_dominated_convergence (fun p => C*‖onTest d f p‖)
    (fun n => (win_int m d ht ho hw hf i n).aestronglyMeasurable) (hi.norm.const_mul C)
  · exact fun n => Eventually.of_forall fun p => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (u n _) (norm_nonneg _))
  · exact Eventually.of_forall fun p => (window_limit p.2 i).mul_const _

end
end OnePatch.Physical.Geometry.Frequency

