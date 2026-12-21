import DualOperator

namespace OnePatch.Physical.Geometry.Frequency
open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {O : Set E} {f : E × ℝ → ℂ}

variable {J : Type*} [Fintype J] (a : J → Monomial E)

def field (p : E × ℝ) := ∑ i, (a i).X p
def adjoint (p : E × ℝ) := ∑ i, (a i).b p

def Strong (O : Set E) (u : E × ℝ → ℂ) : Prop :=
  ∀ p ∈ O ×ˢ (univ : Set ℝ), ∑ i, (a i).strong u p = 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
  {ν : Measure ℝ} (d : Gaussian.Data (E →ᵇ ℂ) ν T)
  {k : ℕ} (ht : 0 < T) (ho : m O < ⊤)
  (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))

omit [MeasurableSpace E] [BorelSpace E] in
theorem form (hf : Transport.Test (O ×ˢ univ) f) (p : E × ℝ) :
    fderiv ℝ f p (field a p) + adjoint a p * f p =
      ∑ i, ((a i).term O).time f p := by
  rw [field,adjoint,map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (a i).time_eq hf p

theorem compact_equation (hO : IsOpen O)
    (hu : ContDiff ℝ ∞ (fun p : E × ℝ => d.K p.2 p.1))
    (h : Strong a O (fun p => d.K p.2 p.1)) :
    CompactEquation (fun i => (a i).term O) m d := by
  let u := fun p : E × ℝ => d.K p.2 p.1
  intro g hg
  have hi (i : J) : Integrable (fun p => g p * (-(a i).strong u p)) ((m.restrict O).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((hg.1.continuous.mul ((a i).strong_smooth hu).continuous.neg).integrable_of_hasCompactSupport
      (μ := m.prod volume) hg.compact.mul_right).integrableOn
  have he (i : J) := (a i).duality m hO hg hu
  change ∑ i, ∫ p, ((a i).term O).frequency g p * u p ∂((m.restrict O).prod volume) = 0
  refine Eq.trans (Finset.sum_congr rfl fun i _ => he i) ?_
  rw [← integral_finset_sum _ (fun i _ => hi i)]
  apply integral_eq_zero_of_ae
  filter_upwards with p
  change ∑ i, g p * (-(a i).strong u p) = 0
  rw [← Finset.mul_sum,Finset.sum_neg_distrib]
  by_cases hp : p ∈ O ×ˢ (univ : Set ℝ)
  · rw [show ∑ i, (a i).strong u p = 0 from h p hp,neg_zero,mul_zero]
  · rw [hg.zero hp,zero_mul]

include ht ho hw in
theorem strong_to_weak (hO : IsOpen O)
    (hu : ContDiff ℝ ∞ (fun p : E × ℝ => d.K p.2 p.1))
    (h : Strong a O (fun p => d.K p.2 p.1)) :
    Transport.TransportEquation (inverseTest m O d) (O ×ˢ univ) (field a) (adjoint a) :=
  weak _ m d ht ho hw (compact_equation a m d hO hu h) (fun _ hf => form a hf)

end
end OnePatch.Physical.Geometry.Frequency

