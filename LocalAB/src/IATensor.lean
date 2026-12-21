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

/-- Coordinate bilinear forms with both arguments in the given frame. -/
def inFrame (σ : E → E →L[ℝ] E) (F : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x : E) : RankTwo.Tensor E :=
  let B := (ContinuousLinearMap.compL ℝ E E ℝ).flip (σ x)
  let D := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm
    (D.comp (B.comp ((F x).comp (σ x))))

variable {F : E → E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem inFrame_pair (σ : E → E →L[ℝ] E) (F : E → E →L[ℝ] E →L[ℝ] ℝ)
    (x v w : E) :
    pair (inFrame σ F x) v w = F x (σ x v) (σ x w) := by
  unfold pair inFrame
  dsimp only
  rw [show ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm _).curryLeft =
        _ from ContinuousLinearMap.curry_uncurryLeft _]
  exact congrArg (fun L : E →L[ℝ] ℝ => L w)
    ((continuousMultilinearCurryFin1 ℝ E ℝ).apply_symm_apply ((F x (σ x v)).comp (σ x)))

omit [FiniteDimensional ℝ E] in
theorem inFrame_smooth (hs : ContDiffOn ℝ ∞ σ U) (hf : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (inFrame σ F) U := by
  let B := (ContinuousLinearMap.compL ℝ E E ℝ).flip
  let D := (continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact C.contDiff.comp_contDiffOn ((contDiffOn_const (c := D)).clm_comp
    ((B.contDiff.comp_contDiffOn hs).clm_comp (hf.clm_comp hs)))

omit [FiniteDimensional ℝ E] in
theorem inFrame_zero {x : E} (hi : (σ x).IsInvertible) (hz : inFrame σ F x = 0) :
    F x = 0 := by
  obtain ⟨e,he⟩ := hi
  ext v w
  obtain ⟨v,rfl⟩ := e.surjective v
  obtain ⟨w,rfl⟩ := e.surjective w
  have h := inFrame_pair σ F x v w
  rw [hz,← he] at h
  exact h.symm

end
end OnePatch.Physical.Geometry.Contour
