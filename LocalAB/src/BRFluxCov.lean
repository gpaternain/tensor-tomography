import BRFlux

/-! Recover the coordinate equation from the covariant divergence in an
orthonormal frame. Each connection coefficient acts once on each index. -/
namespace OnePatch.RankTwo
open Set MeasureTheory Filter Topology Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E Q ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {d : E → ℝ} {f : E → Tensor E} {g : Frame E} {a : E → Form E} {O : Set E}

/-- The trace of the covariant derivative vanishes in every component. -/
def CovariantSolenoidal (g : Frame E) (f : E → Tensor E) (O : Set E) : Prop :=
  ∀ x ∈ O, ∀ j, ∑ i,
    (fderiv ℝ (fun y => pair (f y) (e i) (e j)) x (g.σ x (e i)) -
      pair (f x) (g.Γ x (e i) (e i)) (e j) -
      pair (f x) (e i) (g.Γ x (e i) (e j))) = 0

omit [FiniteDimensional ℝ E] in
private theorem pair_left (A : Tensor E) (u v : E) :
    ∑ i, ⟪e i, u⟫ * pair A (e i) v = pair A u v := by
  let L : E →ₗ[ℝ] ℝ := {
    toFun := fun z => pair A z v
    map_add' := fun z w => by simp only [pair,map_add,ContinuousLinearMap.add_apply]
    map_smul' := fun r z => by
      simp only [pair,map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply] }
  have h := congrArg L (e.sum_repr' u)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem pair_right (A : Tensor E) (u v : E) :
    ∑ i, ⟪e i, v⟫ * pair A u (e i) = pair A u v := by
  have h := congrArg (continuousMultilinearCurryFin1 ℝ E ℝ (A.curryLeft u)) (e.sum_repr' v)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

omit [FiniteDimensional ℝ E] in
private theorem first_index (A : Tensor E) (C : E →L[ℝ] E →L[ℝ] E) (s : ℝ) (j : ι)
    (metric : ∀ v w u, ⟪u, C v w⟫ = -⟪w, C v u⟫) :
    ∑ i, pair A (e i) (e j) * (s * ∑ k, ⟪e k, C (e k) (e i)⟫) =
      -(s * ∑ i, pair A (C (e i) (e i)) (e j)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← pair_left e A (C (e k) (e k)) (e j),Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [metric (e k) (e i) (e k)]
  ring

omit [FiniteDimensional ℝ E] in
private theorem second_index (A : Tensor E) (C : E →L[ℝ] E →L[ℝ] E) (s : ℝ)
    (metric : ∀ v w u, ⟪u, C v w⟫ = -⟪w, C v u⟫) :
    (∑ j, ∑ i, (s * pair A (e i) (e j)) • C (e i) (e j)) =
    ∑ j, (-(s * ∑ i, pair A (e i) (C (e i) (e j)))) • e j := by
  let z := ∑ j, ∑ i, (s * pair A (e i) (e j)) • C (e i) (e j)
  apply (e.sum_repr' z).symm.trans
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp only [z,inner_sum,real_inner_smul_right,Finset.mul_sum,← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← pair_right e A (e i) (C (e i) (e k)),Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [metric (e i) (e j) (e k)]
  ring

private theorem div_column (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (x : E)
    (metric : ∀ v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (volume : ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫) (j : ι) :
    coordDiv e (column e d g f j) x = d x * ∑ i,
      (fderiv ℝ (fun y => pair (f y) (e i) (e j)) x (g.σ x (e i)) -
        pair (f x) (g.Γ x (e i) (e i)) (e j)) := by
  let A := fun i y => pair (f y) (e i) (e j)
  let B := fun i y => d y • g.σ y (e i)
  have ha (i : ι) : DifferentiableAt ℝ (A i) x :=
    (smooth_pair hf _ _).differentiable (by simp) x
  have hb (i : ι) : DifferentiableAt ℝ (B i) x :=
    (hd.smul (hσ.clm_apply contDiff_const)).differentiable (by simp) x
  have he : column e d g f j = fun y => ∑ i, A i y • B i y := by
    funext y
    apply Finset.sum_congr rfl
    intro i _
    simp only [A,B,smul_smul,mul_comm]
  rw [he,coordDiv_sum e (fun i y => A i y • B i y) x (fun i => (ha i).smul (hb i))]
  have hr (i : ι) := coordDiv_smul e (ha i) (hb i)
  simp only [hr,Finset.sum_add_distrib]
  simp only [A,B,volume,map_smul,smul_eq_mul,← Finset.mul_sum]
  rw [first_index e (f x) (g.Γ x) (d x) j metric,Finset.sum_sub_distrib,mul_sub,neg_add_eq_sub]

theorem solenoidal_of_covariant (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ)
    (metric : ∀ x ∈ O, ∀ v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (volume : ∀ x ∈ O, ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫)
    (h : CovariantSolenoidal e g f O) : Solenoidal e d g f O := by
  intro x hx
  rw [second_index e (f x) (g.Γ x) (d x) (metric x hx),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [← add_smul,div_column e hd hf hσ x (metric x hx) (volume x hx),← sub_eq_add_neg,
    ← mul_sub,← Finset.sum_sub_distrib,h x hx j,mul_zero,zero_smul]

end
end OnePatch.RankTwo
