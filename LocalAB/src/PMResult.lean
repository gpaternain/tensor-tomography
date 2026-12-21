import PMBox
import PMApply

/-! Holomorphic extension for a local solution, assuming only a smooth
label of the trajectories and polynomiality in two open end patches. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets Metric OnePatch.Midpoint
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*}
    {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {L : (ℝ × E) × E → E × E}
    {s t : ℝ}

variable [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {n : ℕ}

/-- The small radius is fixed before the chart tube, first integrals,
end regions and solution. The transport equation is uncut on D. -/
theorem LocalSpray.midpoint (R : LocalSpray E ι) (b : OrthonormalBasis (Fin n) ℝ E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × E) × E → ℂ, ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2) →
      ∃ r : ℝ, 0 < r ∧ HolomorphicSlope b u r := by
  obtain ⟨ρ,hρ,chart⟩ := R.chart b
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε D O L s t h slab range one u smooth source regular
  obtain ⟨a,ha,hc,hd,hv,hp,ht⟩ := h.cutoff
  exact chart ε he hε u D O a ⟨h.domain,h.ends,h.sub,slab,smooth,source,regular,
    range,one,ha,hc,hd,hv,hp,ht⟩

end
end OnePatch.Angular.Calculus.Realization
