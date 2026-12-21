import JTarget
import JPair
import PMThree

namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real Metric
open OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {p : ℕ}

theorem joint_back {u : (ℝ × X) × (Fin p → ℝ) → ℂ}
    (h : Joint (fun z : WithLp 2 (ℝ × X) × (Fin p → ℝ) =>
      u ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X) z.1,z.2))) : Joint u := by
  obtain ⟨W,r,hr,hc,hh,he⟩ := h
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using e.symm.continuous.tendsto 0
  have hn : e.symm ⁻¹' ball 0 r ∈ 𝓝 (0 : ℝ × X) := ht (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hse⟩ := Metric.mem_nhds_iff.mp hn
  have h₁ : ∀ y ∈ ball (0 : ℝ × X) (min s r), e.symm y ∈ ball 0 r :=
    fun _ hy => hse (ball_subset_ball (min_le_left _ _) hy)
  have h₂ : ∀ {A : Type} [NormedAddCommGroup A], ball (0 : A) (min s r) ⊆ ball 0 r :=
    fun {_} _ => ball_subset_ball (min_le_right _ _)
  refine ⟨fun z => W (e.symm z.1,z.2),min s r,lt_min hs hr,?_,?_,?_⟩
  · intro y hy z hz
    exact (hc _ (h₁ y hy) _ (h₂ hz)).comp (y,z)
      ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  · intro y hy
    exact (hh _ (h₁ y hy)).mono h₂
  · intro y hy x hx
    have hg := he _ (h₁ y hy) _ (h₂ hx)
    change W (e.symm y,realAngles x) = u (e (e.symm y),x) at hg
    rw [e.apply_symm_apply] at hg
    exact hg

end
end OnePatch.Midpoint
