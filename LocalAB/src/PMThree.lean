import PMResult

/-! The physical three-dimensional specialization. All volume, basis and
finite-dimensional instances are resolved here. -/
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

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem midpoint_three (R : LocalSpray Plane ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × Plane) × Plane → ℂ, ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2) →
      ∃ r : ℝ, 0 < r ∧ HolomorphicSlope (EuclideanSpace.basisFun (Fin 2) ℝ) u r := by
  haveI : Measure.IsAddHaarMeasure ((volume : Measure Plane).prod (volume : Measure Plane)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Phase Plane)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod
      ((volume : Measure Plane).prod (volume : Measure Plane)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × Plane)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Plane))
    infer_instance
  exact R.midpoint (EuclideanSpace.basisFun (Fin 2) ℝ)

end
end OnePatch.Angular.Calculus.Realization
