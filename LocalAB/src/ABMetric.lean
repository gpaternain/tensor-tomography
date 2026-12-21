import ABScalar
import ABAtlasRegular

/-! The local theorems for a smooth Riemannian metric on an open set.
The n−1 real velocity coordinates are stereographic coordinates.
The pole can be any direction omitted by the chosen patch. The point
in the unit tangent bundle represented by z has coordinates
`(z.1, (field A U a z).1)`. Both tensors are in base coordinates. -/
namespace OnePatch.Physical.Geometry.Contour.LocalAtlas
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E}
    {k : ℕ} {p : E × Coordinates E} {u : E × Coordinates E → ℝ}
    {s : E → ℝ} {r : ℝ} {γ : ℝ → E × Coordinates E}

omit [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] in
private theorem metric_data (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U) :
    (∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (metricFrame A U) x) ∧
    (∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (leviFrame (metricFrame A U)).Γ x) ∧
    (metricFrame A U p.1).IsInvertible := by
  obtain ⟨hs,hi,_⟩ := metricFrame_spec hA
  exact ⟨(ho.eventually_mem hp).mono fun _ hx => hs.contDiffAt (ho.mem_nhds hx),
    (ho.eventually_mem hp).mono fun _ hx => levi_smooth ho hx hs hi,hi _ hp⟩

/-- Theorem A, tensor source of any positive rank. -/
theorem theoremA (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    {f : E → E [×(k+1)]→L[ℝ] ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (field A U a z) = diag (f z.1) (field A U a z).1)
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z)
    (hγ : γ 0 = p)
    (vel : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A U a (γ t)) t)
    (his : ∀ᶠ t in 𝓝 0, t ≠ 0 → TensorGerm A U a k u (γ t)) :
    ∃ r, AngularBall u p r := by
  obtain ⟨hσ,hΓ,hi⟩ := metric_data (p := p) ho hA hp
  refine (transport a (metricFrame A U)).theoremA (k := k)
    (f := tensorInFrame (metricFrame A U) f) dim hσ hΓ hi (chart_analytic a p.2)
    (source_in_frame hu) hw hγ vel ?_
  have ht : Tendsto γ (𝓝 0) (𝓝 p) := by
    rw [← hγ]
    exact vel.self_of_nhds.continuousAt
  have hb : Tendsto (fun t => (γ t).1) (𝓝 0) (𝓝 p.1) :=
    continuousAt_fst.tendsto.comp ht
  filter_upwards [his,hb.eventually (ho.eventually_mem hp)] with t h ht'
  exact fun hn => (tensor_germ_iff (p := γ t) ho hA ht').mp (h hn)

/-- Theorem B, tensor source of any positive rank. Only the extension
and the one-sided data are used in addition to the local equation. -/
theorem theoremB (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    {f : E → E [×(k+1)]→L[ℝ] ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (field A U a z) = diag (f z.1) (field A U a z).1)
    (he : AngularBall u p r)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, TensorGerm A U a k u (x,v))
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (field A U a p).1 = 0) :
    TensorGerm A U a k u p := by
  obtain ⟨hσ,hΓ,hi⟩ := metric_data (p := p) ho hA hp
  apply (tensor_germ_iff ho hA hp).mpr
  refine (transport a (metricFrame A U)).theoremB (k := k)
    (f := tensorInFrame (metricFrame A U) f) dim hσ hΓ hi (chart_analytic a p.2)
    (source_in_frame hu) he ?_ hs hs0 hsd ht
  filter_upwards [side,ho.eventually_mem hp] with x hx hx'
  intro hn
  obtain ⟨v,hv,h⟩ := hx hn
  exact ⟨v,hv,(tensor_germ_iff (p := (x,v)) ho hA hx').mp h⟩

/-- Theorem A, scalar source. -/
theorem theoremA_scalar (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    {f : E → ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (field A U a z) = f z.1)
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z)
    (hγ : γ 0 = p)
    (vel : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A U a (γ t)) t)
    (his : ∀ᶠ t in 𝓝 0, t ≠ 0 → ∀ᶠ z in 𝓝 (γ t), u z = 0) :
    ∃ r, AngularBall u p r := by
  obtain ⟨hσ,hΓ,hi⟩ := metric_data (p := p) ho hA hp
  exact (transport a (metricFrame A U)).theoremA_scalar (f := f)
    dim hσ hΓ hi (chart_analytic a p.2) hu hw hγ vel his

/-- Theorem B, scalar source. -/
theorem theoremB_scalar (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U)
    {f : E → ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (field A U a z) = f z.1)
    (he : AngularBall u p r)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, ∀ᶠ z in 𝓝 (x,v), u z = 0)
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (field A U a p).1 = 0) :
    ∀ᶠ z in 𝓝 p, u z = 0 := by
  obtain ⟨hσ,hΓ,hi⟩ := metric_data (p := p) ho hA hp
  exact (transport a (metricFrame A U)).theoremB_scalar (f := f)
    dim hσ hΓ hi (chart_analytic a p.2) hu he side hs hs0 hsd ht

#print axioms theoremA
#print axioms theoremB
#print axioms theoremA_scalar
#print axioms theoremB_scalar
end
end OnePatch.Physical.Geometry.Contour.LocalAtlas
