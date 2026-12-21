import IAMetric
import NRCoordinates
import KOneSide

/-! Realization of the local hypotheses in a stereographic chart.
The frame and its connection are obtained from a smooth metric on
an arbitrary open set of the model space. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

namespace LocalAtlas
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Coordinates (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (Module.finrank ℝ E - 1) → ℝ

def coordEquiv (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Coordinates E ≃L[ℝ] AnglesN E :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Coordinates,AnglesN])

variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)] (a : Vel E)

/-- The stereographic chart from pole a, with ordinary real components. -/
def chart : VelocityChart E (Coordinates E) where
  θ := anglesToN a ∘ coordEquiv E
  chart := (angles_openN a).comp (coordEquiv E).toHomeomorph.isOpenEmbedding
  analytic := ((angles_analyticN a).comp (coordEquiv E).contDiff).analyticOnNhd

theorem chart_analytic (v : Coordinates E) :
    AnalyticAt ℝ (chart a).radial ((chart a).θ v).val := by
  let w := ((chart a).θ v).val
  have hw : ‖w‖ = 1 := ((chart a).θ v).property
  have hn : w ≠ a.val := angles_avoidN a (coordEquiv E v)
  have hfrom : ContDiffAt ℝ ω (anglesFromN a) w := by
    let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
      (Module.finrank ℝ E - 1) (ne_zero_of_mem_unit_sphere (sphereUnit.symm a))).repr
    have h : innerSL ℝ a.val w ≠ 1 := fun h =>
      hn ((inner_eq_one_iff_of_norm_one a.property hw).mp h).symm
    exact e.contDiff.contDiffAt.comp w (contDiffOn_stereoToFun.contDiffAt
      ((innerSL ℝ a.val).continuous.continuousAt.eventually_ne h))
  let N := fun z : E => ‖z‖⁻¹ • z
  have ne := hw.trans_ne one_ne_zero
  have hN : ContDiffAt ℝ ω N w :=
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.mp ne)).inv ne).smul contDiffAt_id
  have hNw : N w = w := by simp [N,hw]
  have hr : ContDiffAt ℝ ω ((coordEquiv E).symm ∘ anglesFromN a ∘ N) w :=
    (coordEquiv E).symm.contDiff.contDiffAt.comp w
      ((show ContDiffAt ℝ ω (anglesFromN a) (N w) by rw [hNw]; exact hfrom).comp w hN)
  apply hr.analyticAt.congr
  filter_upwards [(chart a).radial_image v] with z hz
  change (coordEquiv E).symm (anglesFromN a (‖z‖⁻¹ • z)) = _
  rw [← hz.2]
  change (coordEquiv E).symm (anglesFromN a (anglesToN a _).val) = _
  rw [angles_leftN,ContinuousLinearEquiv.symm_apply_apply]

theorem chart_covers (w : Vel E) (hw : w.val ≠ a.val) :
    ∃ v : Coordinates E, (chart a).θ v = w := by
  refine ⟨(coordEquiv E).symm (anglesFromN a w.val),Subtype.ext ?_⟩
  change (anglesToN a (coordEquiv E ((coordEquiv E).symm (anglesFromN a w.val)))).val = w.val
  rw [ContinuousLinearEquiv.apply_symm_apply,angles_rightN a w.property hw]

variable [FiniteDimensional ℝ E]

/-- The geodesic vector field in the stereographic velocity chart.
The transport carrier in the archive stores the identically zero test
solution. The actual solution is an independent germ in A and B. -/
def transport (σ : E → E →L[ℝ] E) : FrameTransport (chart a) 0 :=
  let g := leviFrame σ
  let skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0 := by
    intro x v
    change ⟪v,(leviFrame σ).Γ x v v⟫ = 0
    linarith [leviFrame_metric σ x v v v]
  let L := coordEquiv E
  let Y := fun z : E × Coordinates E => motionN a g (z.1,L z.2)
  { g := g
    f := 0
    X := fun z => ((Y z).1,L.symm (Y z).2)
    base := fun z => (motion_componentsN a g skew (z.1,L z.2)).1
    turn := by
      intro z
      have hd := (((angles_analyticN a).differentiable (by simp)) (L z.2)).hasFDerivAt.comp
        z.2 (L.hasFDerivAt)
      change fderiv ℝ ((fun u => (anglesToN a u).val) ∘ L) z.2 (L.symm (Y z).2) = _
      rw [hd.fderiv,ContinuousLinearMap.comp_apply]
      change fderiv ℝ (fun u => (anglesToN a u).val) (L z.2) (L (L.symm (Y z).2)) = _
      rw [L.apply_symm_apply]
      exact (motion_componentsN a g skew (z.1,L z.2)).2
    smooth := differentiable_const _
    equation := by
      intro z
      change fderiv ℝ (fun _ : E × Coordinates E => (0:ℝ)) z _ = 0
      rw [fderiv_const_apply]
      rfl }

end LocalAtlas
end
end OnePatch.Physical.Geometry.Contour
