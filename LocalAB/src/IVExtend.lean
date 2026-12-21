import IVReduce
import Mathlib.Analysis.NormedSpace.Pointwise

/-! Extending frame and tensor data off a closed ball. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


open Metric

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {σ τ : E → E →L[ℝ] E} {f : E → RankTwo.Tensor E}

/-- Agreement of two frames near a point gives agreement of their
Levi-Civita coefficients on a neighborhood of the same point. -/
theorem leviFrame_congr {x : E} (h : τ =ᶠ[𝓝 x] σ) :
    (leviFrame τ).Γ =ᶠ[𝓝 x] (leviFrame σ).Γ := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have he : τ =ᶠ[𝓝 y] σ := hy
  ext v w
  apply ext_inner_left ℝ
  intro u
  simp only [leviFrame_inner,frameKoszul,frameBracket,he.eq_of_nhds,he.fderiv_eq (𝕜 := ℝ)]

/-- Radial contraction into a given neighborhood, equal to the identity
on a slightly larger ball than the given closed unit ball. -/
theorem contract_ball (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U) :
    ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ x, r x ∈ U) ∧
      ∀ x ∈ closedBall (0:E) 1, r =ᶠ[𝓝 x] id := by
  obtain ⟨δ,hδ,hU⟩ := (isCompact_closedBall (0:E) 1).exists_thickening_subset_open ho hu
  rw [thickening_closedBall hδ zero_le_one] at hU
  let b : ContDiffBump (0:E) := ⟨δ / 2 + 1,δ + 1,by positivity,by linarith⟩
  refine ⟨fun x => b x • x,b.contDiff.smul contDiff_id,?_,?_⟩
  · intro x
    apply hU
    rw [mem_ball,dist_zero_right]
    change ‖b x • x‖ < δ + 1
    by_cases hx : ‖x‖ < δ + 1
    · rw [norm_smul,Real.norm_of_nonneg b.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x) b.le_one) hx
    · have hb : b x = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]
        exact le_of_not_gt hx)
      rw [hb,zero_smul,norm_zero]
      positivity
  · intro x hx
    have hi : x ∈ ball (0:E) b.rIn :=
      closedBall_subset_ball (show 1 < δ/2+1 by linarith) hx
    filter_upwards [isOpen_ball.mem_nhds hi] with y hy
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hy),one_smul,id_eq]

/-- Simultaneous extension by precomposition, preserving invertibility
of the frame and symmetry of the tensor everywhere. -/
theorem extend_ball (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible)
    (hf : ContDiffOn ℝ ∞ f U)
    (hs : ∀ x ∈ U, ∀ v w, pair (f x) v w = pair (f x) w v) :
    ∃ (τ : E → E →L[ℝ] E) (k : E → RankTwo.Tensor E),
      ContDiff ℝ ∞ τ ∧ (∀ x, (τ x).IsInvertible) ∧
      ContDiff ℝ ∞ k ∧ RankTwo.Symmetric k ∧
      ∀ x ∈ closedBall (0:E) 1, τ =ᶠ[𝓝 x] σ ∧ k =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hU,he⟩ := contract_ball ho hu
  refine ⟨σ ∘ r,f ∘ r,?_,fun x => hinv _ (hU x),?_,fun x => hs _ (hU x),?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      (hσ.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      (hf.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  · intro x hx
    exact ⟨(he x hx).fun_comp σ,(he x hx).fun_comp f⟩

end
end OnePatch.Physical.Geometry.Contour

