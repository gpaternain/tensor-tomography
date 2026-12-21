import ProbeExpansion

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
include ht ho hw

theorem block_limit (j : ℕ) (v : Bool) (hf : Transport.Test (O ×ˢ univ) f) :
    Tendsto (fun n => ∫ p, freqBlock j v (probe f n) p * d.K p.2 p.1
      ∂((m.restrict O).prod volume)) atTop (𝓝 (inverseTest m O d (timeBlock j v f))) := by
  have h (i : ℕ) := (win_limit m d ht ho hw (timeBlock_test (j-i) v hf) i).const_mul (coef j i)
  have ts := tendsto_finset_sum (Finset.range (j+1)) (fun i _ => h i)
  have he :
      (∑ i ∈ Finset.range (j+1), coef j i *
        ((if i = 0 then 1 else 0 : ℂ) * inverseTest m O d (timeBlock (j-i) v f))) =
        inverseTest m O d (timeBlock j v f) := by
    rw [Finset.sum_eq_single 0]
    · simp only [coef_zero,if_true,one_mul,Nat.sub_zero]
    · intro i _ hi
      rw [if_neg hi,zero_mul,mul_zero]
    · simp
  rw [he] at ts
  refine ts.congr' (Eventually.of_forall fun n => ?_)
  simp_rw [expansion d j v hf]
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · exact fun i _ => (win_int m d ht ho hw (timeBlock_test (j-i) v hf) i n).const_mul _

theorem block_int (j : ℕ) (v : Bool) (hf : Transport.Test (O ×ˢ univ) f) (n : ℕ) :
    Integrable (fun p => freqBlock j v (probe f n) p * d.K p.2 p.1)
      ((m.restrict O).prod volume) := by
  simp_rw [expansion d j v hf]
  apply integrable_finset_sum
  exact fun i _ => (win_int m d ht ho hw (timeBlock_test (j-i) v hf) i n).const_mul _

end
end OnePatch.Physical.Geometry.Frequency

