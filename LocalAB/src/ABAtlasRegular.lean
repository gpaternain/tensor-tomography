import ABAtlasMetric
import KInput

/-! Tensor germs with base-coordinate coefficients in the metric chart.
Both the source and the potential are evaluated on the physical velocity. -/
namespace OnePatch.Physical.Geometry.Contour.LocalAtlas
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E}
    {k : ℕ} {p : E × Coordinates E} {u : E × Coordinates E → ℝ}

/-- X in the stereographic chart from pole a. Its first component is
the base-coordinate velocity of the geodesic. -/
def field (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (a : Vel E) :=
  (transport a (metricFrame A U)).X

theorem field_base (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (a : Vel E)
    (z : E × Coordinates E) :
    (field A U a z).1 = metricFrame A U z.1 ((chart a).θ z.2).val :=
  (transport a (metricFrame A U)).base z

theorem unit_speed (hA : SmoothMetric A U) {z : E × Coordinates E} (hz : z.1 ∈ U) :
    A z.1 (field A U a z).1 (field A U a z).1 = 1 := by
  rw [field_base,(metricFrame_spec hA).2.2 z.1 hz,real_inner_self_eq_norm_sq,
    ((chart a).θ z.2).property,one_pow]

/-- A smooth symmetric rank k tensor in the base coordinates, representing
the solution on a product neighbourhood in the unit bundle. -/
def TensorGerm (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (a : Vel E) (k : ℕ)
    (u : E × Coordinates E → ℝ) (p : E × Coordinates E) : Prop :=
  ∃ b : E → E [×k]→L[ℝ] ℝ,
    (∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ b x ∧ Polarization.Symmetric (b x)) ∧
    ∀ᶠ z in 𝓝 p, u z = diag (b z.1) (field A U a z).1

/-- In either direction the choice of frame preserves local regularity. -/
theorem tensor_germ_iff (ho : IsOpen U) (hA : SmoothMetric A U) (hp : p.1 ∈ U) :
    TensorGerm A U a k u p ↔ Regular ((chart a).tensorFields k) u p := by
  letI := FiniteDimensional.complete ℝ E
  let σ := metricFrame A U
  obtain ⟨hs,hi,_⟩ := metricFrame_spec hA
  constructor
  · rintro ⟨b,hb,he⟩
    obtain ⟨d,hd,hbd⟩ := smooth_germ (hb.mono fun _ hx => hx.1)
    have h : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (tensorInFrame σ d) x :=
      (ho.eventually_mem hp).mono fun _ hx =>
        (tensorInFrame_smooth hs hd.contDiffOn).contDiffAt (ho.mem_nhds hx)
    obtain ⟨e,he',heq⟩ := smooth_germ h
    refine ⟨_,⟨e,he',rfl⟩,?_⟩
    filter_upwards [he,continuousAt_fst.tendsto.eventually hbd,
      continuousAt_fst.tendsto.eventually heq] with z hz h1 h2
    change u z = e z.1 (fun _ => ((chart a).θ z.2).val)
    rw [hz,field_base,h1,← h2]
    rfl
  · rintro ⟨_,⟨b,hb,rfl⟩,he⟩
    let τ := fun x => (σ x).inverse
    let d := tensorInFrame τ (fun x => Symmetrize.average (b x))
    have ht : ContDiffOn ℝ ∞ τ U := by
      intro x hx
      exact ((hi x hx).contDiffAt_map_inverse.comp x
        (hs.contDiffAt (ho.mem_nhds hx))).contDiffWithinAt
    have hd : ContDiffOn ℝ ∞ d U :=
      tensorInFrame_smooth ht (Symmetrize.smooth hb).contDiffOn
    refine ⟨d,?_,?_⟩
    · filter_upwards [ho.eventually_mem hp] with x hx
      exact ⟨hd.contDiffAt (ho.mem_nhds hx),
        tensorInFrame_symmetric (Symmetrize.symmetric (b x))⟩
    · filter_upwards [he,continuousAt_fst.tendsto.eventually (ho.eventually_mem hp)] with z hz hz'
      have e : τ z.1 (field A U a z).1 = ((chart a).θ z.2).val := by
        rw [field_base]
        exact (hi z.1 hz').inverse_apply_eq.mpr rfl
      change u z = diag (Symmetrize.average (b z.1)) (τ z.1 (field A U a z).1)
      rw [e,Symmetrize.diagonal]
      exact hz

theorem source_in_frame {f : E → E [×(k+1)]→L[ℝ] ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (field A U a z) = diag (f z.1) (field A U a z).1) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z ((transport a (metricFrame A U)).X z) =
        tensorInFrame (metricFrame A U) f z.1 (fun _ => ((chart a).θ z.2).val) := by
  filter_upwards [hu] with z hz
  refine ⟨hz.1,hz.2.trans ?_⟩
  rw [field_base]
  rfl

#print axioms tensor_germ_iff
end
end OnePatch.Physical.Geometry.Contour.LocalAtlas
