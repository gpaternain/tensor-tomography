import JMidpoint
import JExtension

/-! Angular regularity with an arbitrary number of slope coordinates.
The multiplier threshold precedes both the tube and the solution. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology
open OnePatch.Angular.Calculus.Realization
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6800

variable {ι : Type*} {n : ℕ}

/-- The same complex ball works at every base derivative order. -/
theorem joint_spray (R : LocalSpray (EuclideanSpace ℝ (Fin n)) ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε, 0 < ε → ε < ρ →
      ∀ D O L s t, LabelBox R ε D O L s t →
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) →
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) → (∀ z ∈ D, R.χ z.1 z.2 = 1) →
      ∀ u : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℂ,
      ContDiffOn ℝ ∞ u D →
      (∀ z ∈ D, QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
        (curry u)) z.1 z.2) →
      (∀ z ∈ O, QuadraticSlope (curry u) z.1 z.2) →
      Joint (fun z : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin n → ℝ) =>
        u (z.1,slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) z.2)) := by
  let X := EuclideanSpace ℝ (Fin n)
  haveI : Measure.IsAddHaarMeasure ((volume : Measure X).prod (volume : Measure X)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (OnePatch.Angular.Calculus.Realization.Phase X)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod
      ((volume : Measure X).prod (volume : Measure X)))
    exact Measure.prod.instIsAddHaarMeasure _ _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × X)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure X))
    infer_instance
  obtain ⟨ρ,hρ,h⟩ := R.midpoint (EuclideanSpace.basisFun (Fin n) ℝ)
  refine ⟨ρ,hρ,?_⟩
  intro ε he hε D O L s t box slab range ones u smooth source regular
  obtain ⟨r,hr,hg⟩ := h ε he hε D O L s t box slab range ones u smooth source regular
  apply slope_joint hr hg
  filter_upwards [box.domain.mem_nhds box.center] with z hz
  exact smooth.contDiffAt (box.domain.mem_nhds hz)

end
end OnePatch.Midpoint

namespace OnePatch.Physical.Geometry.Contour
open OnePatch.Midpoint
open Function Filter Topology Metric OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6800

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The rescaling and change of axes give linear isomorphisms. This
formulation lets both extensions use the very same germ. -/
def JointChart (F : Space Z → ℝ × Z → ℂ) : Prop :=
  ∃ (n : ℕ) (v : (ℝ × EuclideanSpace ℝ (Fin n)) × (Fin n → ℝ) → ℂ)
    (A : Space Z →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin n)))
    (B : (ℝ × Z) ≃L[ℝ] (Fin n → ℝ)),
    Joint v ∧ ∀ x y, v (A x,B y) = F x y

theorem JointChart.extension {F : Space Z → ℝ × Z → ℂ} (h : JointChart F) :
    SingleExtension F := by
  obtain ⟨n,v,A,B,hv,eq⟩ := h
  obtain ⟨v',B',_,hv',_,hB',eq'⟩ :=
    hv.normalize_chart (r := 1) (b := 1) (F := F) A B.toContinuousLinearMap
      B.symm.toContinuousLinearMap B.symm_apply_apply (fun x _ y _ => eq x y)
  exact SingleExtension.of_joint hv' A B' hB' one_pos one_pos eq'

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E]

theorem FrameTransport.extension_from_joint_chart (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible) (hm : JointChart (C.difference w 0)) :
    SingleExtension (C.difference w a) := by
  obtain ⟨n,v,A,B,hv,eq⟩ := hm
  exact T.extension_from_joint h a ha hσ hi hv A B.toContinuousLinearMap
    B.symm.toContinuousLinearMap B.symm_apply_apply one_pos one_pos (fun x _ y _ => eq x y)

end
end OnePatch.Physical.Geometry.Contour
