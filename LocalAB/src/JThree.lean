import JMidpoint

/-! The rank-two local theorem with a jointly smooth representative. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

open OnePatch.Angular.Calculus.Realization

variable {ι : Type*}
theorem joint_three (R : LocalSpray Plane ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × Plane) × Plane → ℂ, ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2) →
      Joint (fun z : (ℝ × Plane) × (Fin 2 → ℝ) =>
        u (z.1,slopeFrame (EuclideanSpace.basisFun (Fin 2) ℝ) z.2)) := by
  obtain ⟨ρ,hρ,h⟩ := midpoint_three R
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε D O L s t box slab range ones u smooth source regular
  obtain ⟨r,hr,hg⟩ := h ε he hε D O L s t box slab range ones u smooth source regular
  apply slope_joint hr hg
  filter_upwards [box.domain.mem_nhds box.center] with z hz
  exact smooth.contDiffAt (box.domain.mem_nhds hz)

end
end OnePatch.Midpoint
