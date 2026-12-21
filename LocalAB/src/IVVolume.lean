import IVTrace

/-! The coordinate volume identity for any smooth, torsion-free
orthonormal frame. -/
namespace OnePatch.RankTwo
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) {g : Frame E}


variable [FiniteDimensional ℝ E]

theorem frameDensity_constant_sign (hσ : ContDiff ℝ ∞ g.σ)
    (hinv : ∀ x, (g.σ x).IsInvertible) (x : E) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, frameDensity g y * frameJacobian g y = c := by
  have hf := (frameJacobian_smooth hσ).continuous.continuousAt (x := x)
  rcases lt_or_gt_of_ne (frameJacobian_ne hinv x) with hn | hp
  · refine ⟨-1,?_⟩
    filter_upwards [hf.eventually (gt_mem_nhds hn)] with y hy
    rw [frameDensity,abs_of_neg hy,inv_neg,neg_mul,inv_mul_cancel₀ hy.ne]
  · refine ⟨1,?_⟩
    filter_upwards [hf.eventually (lt_mem_nhds hp)] with y hy
    rw [frameDensity,abs_of_pos hy,inv_mul_cancel₀ hy.ne']

include e in
theorem frameDensity_deriv (hσ : ContDiff ℝ ∞ g.σ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    {x : E} (A : E ≃L[ℝ] E) (hA : A.toContinuousLinearMap = g.σ x) (v : E) :
    fderiv ℝ (frameDensity g) x v =
      -(frameDensity g x * ∑ i, ⟪e i,A.symm ((fderiv ℝ g.σ x v) (e i))⟫) := by
  obtain ⟨c,hc⟩ := frameDensity_constant_sign hσ hinv x
  have df := ((frameDensity_smooth hσ hinv).differentiable (by simp) x).hasFDerivAt
  have dj := ((frameJacobian_smooth hσ).differentiable (by simp) x).hasFDerivAt
  have de := (df.mul dj).unique ((hasFDerivAt_const c x).congr_of_eventuallyEq hc)
  have hd := DFunLike.congr_fun de v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.zero_apply,smul_eq_mul] at hd
  rw [frameJacobian_deriv e hσ A hA] at hd
  apply mul_left_cancel₀ (frameJacobian_ne hinv x)
  linear_combination hd

omit [FiniteDimensional ℝ E] in
theorem frame_column_div (hσ : ContDiff ℝ ∞ g.σ)
    {x : E} (A : E ≃L[ℝ] E) (hA : A.toContinuousLinearMap = g.σ x) (v : E) :
    coordDiv e (fun y => g.σ y v) x =
      ∑ i, ⟪e i, A.symm ((fderiv ℝ g.σ x (g.σ x (e i))) v)⟫ := by
  have df := ((hσ.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  rw [coordDiv,coord_trace_conjugate e A,df.fderiv]
  rw [← hA]
  simp

/-- The vector fields obtained by multiplying each frame column by
the coordinate volume density have the expected Euclidean divergence. -/
theorem frame_volume (hσ : ContDiff ℝ ∞ g.σ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (metric : ∀ x v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (ht : TorsionFree g) (x : E) (i : ι) :
    coordDiv e (fun y => frameDensity g y • g.σ y (e i)) x =
      frameDensity g x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫ := by
  obtain ⟨A,hA⟩ := hinv x
  have hd : DifferentiableAt ℝ (frameDensity g) x :=
    (frameDensity_smooth hσ hinv).differentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun y => g.σ y (e i)) x :=
    (hσ.differentiable (by simp) x).clm_apply (differentiableAt_const _)
  rw [coordDiv_smul e hd hb, frame_column_div e hσ A hA,frameDensity_deriv e hσ hinv A hA,
      ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hzero : ⟪e j,g.Γ x (e i) (e j)⟫ = 0 := by linarith [metric x (e i) (e j) (e j)]
  rw [← inner_sub_right,← map_sub,ht x (e j) (e i),← hA]
  simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply,
    inner_sub_right,hzero,sub_zero]

end
end OnePatch.RankTwo

