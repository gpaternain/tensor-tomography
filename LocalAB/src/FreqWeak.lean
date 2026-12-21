import Action

namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

variable {J : Type*} [Fintype J] (a : J → Term O)

theorem sum_test (g : J → E × ℝ → ℂ) (h : ∀ i, Transport.Test (O ×ˢ univ) (g i))
    (p : E × ℝ) :
    Gaussian.test (fun t => ∑ i, g i (p.1,t)) p.2 = ∑ i, Gaussian.test (fun t => g i (p.1,t)) p.2 := by
  simp only [Gaussian.test,Finset.mul_sum]
  apply integral_finset_sum
  intro i _
  have hp : Continuous (fun t => Gaussian.phase t p.2) := by unfold Gaussian.phase; fun_prop
  have ht := slice_test (h i) p.1
  exact (hp.mul ht.1.continuous).integrable_of_hasCompactSupport ht.compact.mul_left

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
  {ν : Measure ℝ} (d : Gaussian.Data (E →ᵇ ℂ) ν T)
  {k : ℕ} (ht : 0 < T) (ho : m O < ⊤)
  (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))

def CompactEquation (a : J → Term O) (m : Measure E) (d : Gaussian.Data (E →ᵇ ℂ) ν T) :=
  ∀ g, Transport.Test (O ×ˢ univ) g →
    (∑ i, ∫ p, (a i).frequency g p * d.K p.2 p.1 ∂((m.restrict O).prod volume)) = 0

include ht ho hw

theorem inverse_sum (hf : Transport.Test (O ×ˢ univ) f) :
    inverseTest m O d (fun p => ∑ i, (a i).time f p) = ∑ i, inverseTest m O d ((a i).time f) := by
  have hi (i) := tested_int m d ht ho hw ((a i).test hf)
  have he : onTest d (fun p => ∑ i, (a i).time f p) =
      fun p => ∑ i, onTest d ((a i).time f) p := by
    funext p
    simp only [onTest]
    rw [sum_test (fun i => (a i).time f) (fun i => (a i).test hf), Finset.sum_mul]
  simp only [inverseTest]
  rw [he,← integral_prod _ (integrable_finset_sum _ (fun i _ => hi i)),
    integral_finset_sum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => integral_prod _ (hi i)

theorem from_compact (h : CompactEquation a m d) (hf : Transport.Test (O ×ˢ univ) f) :
    inverseTest m O d (fun p => ∑ i, (a i).time f p) = 0 := by
  have hs := tendsto_finset_sum Finset.univ (fun i _ => (a i).limit m d ht ho hw hf)
  rw [inverse_sum a m d ht ho hw hf]
  exact tendsto_nhds_unique hs (tendsto_const_nhds.congr'
    (Eventually.of_forall (fun n => (h _ (probe_test hf n)).symm)))

theorem weak (h : CompactEquation a m d) {X : E × ℝ → E × ℝ} {b : E × ℝ → ℂ}
    (form : ∀ f, Transport.Test (O ×ˢ univ) f →
      ∀ p, fderiv ℝ f p (X p) + b p * f p = ∑ i, (a i).time f p) :
    Transport.TransportEquation (inverseTest m O d) (O ×ˢ univ) X b := by
  refine ⟨inverse_sub m d ht ho hw,?_⟩
  intro g hg
  rw [funext (form g hg)]
  exact from_compact a m d ht ho hw h hg

end
end OnePatch.Physical.Geometry.Frequency

