import IVExtend

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {σ τ : E → E →L[ℝ] E} {f k : E → RankTwo.Tensor E}
    {U : Set E} {φ : ℝ × (E × E) → E × E}

/-- The flow condition depends only on the germ of the frame at the ball. -/
theorem flow_congr (he : ∀ x ∈ closedBall (0:E) 1, τ =ᶠ[𝓝 x] σ)
    (H : GlobalFlow (leviFrame τ) φ) : GlobalFlow (leviFrame σ) φ := by
  let V := {x | τ x = σ x ∧ (leviFrame τ).Γ x = (leviFrame σ).Γ x}
  have hi : closedBall (0:E) 1 ⊆ interior V := by
    intro x hx
    exact mem_interior_iff_mem_nhds.mpr ((he x hx).and (leviFrame_congr (he x hx)))
  obtain ⟨δ,hδ,hU⟩ := (isCompact_closedBall (0:E) 1).exists_thickening_subset_open isOpen_interior hi
  rw [thickening_closedBall hδ zero_le_one] at hU
  refine ⟨H.smooth,H.init,H.speed,H.law,?_⟩
  filter_upwards [H.ode,gt_mem_nhds (show (1:ℝ) < δ+1 by linarith)] with r hr hδr
  intro s z hx hv
  have hc : Continuous (fun t => (φ (t,z)).1) := H.smooth.continuous.fst.comp
    (continuous_id.prodMk continuous_const)
  have hV : (φ (s,z)).1 ∈ interior V := hU (closedBall_subset_ball hδr hx)
  filter_upwards [hr s z hx hv,hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hV)]
    with t ht ht'
  have h' : (φ (t,z)).1 ∈ V := ht'
  have e : geodesicField (leviFrame τ) (φ (t,z)) = geodesicField (leviFrame σ) (φ (t,z)) :=
    Prod.ext (congrArg (fun A : E →L[ℝ] E => A (φ (t,z)).2) h'.1)
      (congrArg (fun A : E →L[ℝ] E →L[ℝ] E => -A (φ (t,z)).2 (φ (t,z)).2) h'.2)
  rwa [← e]

theorem local_flow (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible) :
    GlobalFlow (leviFrame σ) (flow (leviFrame σ)) := by
  obtain ⟨τ,_,ht,hi,_,_,he⟩ := extend_ball ho hu hσ hinv
    (f := (0 : E → RankTwo.Tensor E)) contDiffOn_const (by intros; simp [pair])
  have skew (x v : E) : ⟪v,(leviFrame τ).Γ x v v⟫ = 0 := by linarith [leviFrame_metric τ x v v v]
  have h : GlobalFlow (leviFrame τ) (flow (leviFrame τ)) :=
    flow_spec ht (leviFrame_smooth ht hi) skew
  exact Classical.epsilon_spec ⟨_,flow_congr (fun x hx => (he x hx).1) h⟩

end
end OnePatch.Physical.Geometry.Contour
