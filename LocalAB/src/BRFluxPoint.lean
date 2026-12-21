import BRFlux
namespace OnePatch.RankTwo
open Set MeasureTheory Filter Topology Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E Q ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {d : E → ℝ} {f : E → Tensor E} {g : Frame E} {a : E → Form E} {O : Set E}

omit [FiniteDimensional ℝ E] in
theorem component_deriv {x : E} (ha : DifferentiableAt ℝ a x) (v w : E) :
    fderiv ℝ (fun y => a y v) x w = (fderiv ℝ a x w) v := by
  rw [(ha.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp

omit [FiniteDimensional ℝ E] in
theorem sym_sum (hs : Symmetric f) (x : E) (g : Frame E) (a : E → Form E) :
    (∑ j, ∑ i, pair (f x) (e i) (e j) * cov g a x (e i) (e j)) =
    ∑ i, ∑ j, pair (f x) (e i) (e j) * sym g a x (e i) (e j) := by
  let F := fun i j => pair (f x) (e i) (e j) * cov g a x (e i) (e j)
  have h (i j) : pair (f x) (e i) (e j) * sym g a x (e i) (e j) =
      (F i j + F j i) / 2 := by
    unfold F sym
    rw [hs x (e j) (e i)]
    ring
  change (∑ j, ∑ i, F i j) = _
  simp only [h,← Finset.sum_div,Finset.sum_add_distrib]
  have he : ∑ i, ∑ j, F i j = ∑ j, ∑ i, F i j := Finset.sum_comm
  rw [he]
  ring

theorem flux_divergence (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hs : Symmetric f) (hσ : ContDiff ℝ ∞ g.σ) (ha : ContDiff ℝ ∞ a)
    (sol : Solenoidal e d g f O) {x : E} (hx : x ∈ O) :
    coordDiv e (flux e d g f a) x =
      d x * ∑ i, ∑ j, pair (f x) (e i) (e j) * sym g a x (e i) (e j) := by
  have da := ha.differentiable (by simp) x
  have dc (j : ι) := (smooth_column e hd hf hσ j).differentiable (by simp) x
  have de (j : ι) : DifferentiableAt ℝ (fun y => a y (e j)) x :=
    da.clm_apply (differentiableAt_const _)
  have com (j : ι) :
      coordDiv e (fun y => a y (e j) • column e d g f j y) x =
        coordDiv e (column e d g f j) x * a x (e j) +
          ∑ i, (d x * pair (f x) (e i) (e j)) * (fderiv ℝ a x (g.σ x (e i))) (e j) := by
    rw [coordDiv_smul e (de j) (dc j), mul_comm, component_deriv da]
    congr 1
    simp only [column,map_sum,map_smul,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
  have eq := congrArg (a x) (sol x hx)
  simp only [map_add,map_sum,map_smul,smul_eq_mul,map_zero] at eq
  unfold flux
  rw [coordDiv_sum e (fun j y => a y (e j) • column e d g f j y) x
    (fun j => (de j).smul (dc j))]
  simp only [com,Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_left eq, neg_add_eq_sub, ← sym_sum e hs]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  unfold cov
  ring

end
end OnePatch.RankTwo
