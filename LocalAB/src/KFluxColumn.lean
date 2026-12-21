import KFluxCore

/-! Contract the derivative and the first tensor index in the frame.
The divergence of a column includes the connection in that first
index via the volume identity. -/
namespace OnePatch.AllRanks
open Set
open OnePatch.RankTwo (Frame coordDiv coordDiv_smul)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 180000

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k : ℕ} {d : E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ} {g : Frame E} {O : Set E}

private theorem pair_left (A : E [×(k+1)]→L[ℝ] ℝ) (u : E) (v : Fin k → E) :
    ∑ i, ⟪e i, u⟫ * A (Fin.cons (e i) v) = A (Fin.cons u v) := by
  let L := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v).comp A.curryLeft
  have h := congrArg L (e.sum_repr' u)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h

private theorem first_index (A : E [×(k+1)]→L[ℝ] ℝ) (C : E →L[ℝ] E →L[ℝ] E)
    (s : ℝ) (v : Fin k → E)
    (metric : ∀ v w u, ⟪u, C v w⟫ = -⟪w, C v u⟫) :
    ∑ i, A (Fin.cons (e i) v) * (s * ∑ j, ⟪e j, C (e j) (e i)⟫) =
      -(s * ∑ i, A (Fin.cons (C (e i) (e i)) v)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pair_left e A (C (e j) (e j)) v,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [metric (e j) (e i) (e j)]
  ring

theorem div_column (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (x : E)
    (metric : ∀ v w u, ⟪u, g.Γ x v w⟫ = -⟪w, g.Γ x v u⟫)
    (volume : ∀ i, coordDiv e (fun y => d y • g.σ y (e i)) x =
      d x * ∑ j, ⟪e j, g.Γ x (e j) (e i)⟫) (j : Fin k → ι) :
    coordDiv e (column e d g f j) x = d x * ∑ i,
      ((fderiv ℝ f x (g.σ x (e i))) (Fin.cons (e i) (e ∘ j)) -
        f x (Fin.cons (g.Γ x (e i) (e i)) (e ∘ j))) := by
  let A := fun i y => f y (Fin.cons (e i) (e ∘ j))
  let B := fun i y => d y • g.σ y (e i)
  have ha (i : ι) : DifferentiableAt ℝ (A i) x :=
    (smooth_component hf _).differentiable (by simp) x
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
  simp only [A,B,volume,map_smul,ContinuousMultilinearMap.smul_apply,smul_eq_mul,← Finset.mul_sum,
    component_deriv (hf.differentiable (by simp) x)]
  rw [first_index e (f x) (g.Γ x) (d x) (e ∘ j) metric,
    Finset.sum_sub_distrib,mul_sub,neg_add_eq_sub]

variable [FiniteDimensional ℝ E]

/-- Contraction of the first two indices of the covariant derivative. -/
def CovariantSolenoidal (g : Frame E) (f : E → E [×(k+1)]→L[ℝ] ℝ) (O : Set E) : Prop :=
  ∀ x ∈ O, ∀ j : Fin k → ι,
    ∑ i, Covariant.nabla g f x (Fin.cons (e i) (Fin.cons (e i) (e ∘ j))) = 0

theorem trace_slot (g : Frame E) (f : E → E [×(k+1)]→L[ℝ] ℝ) (x : E)
    (v : E) (w : Fin k → E) :
    Covariant.nabla g f x (Fin.cons v (Fin.cons v w)) =
      (fderiv ℝ f x (g.σ x v)) (Fin.cons v w) - f x (Fin.cons (g.Γ x v v) w) -
      ∑ r, f x (Fin.cons v (Function.update w r (g.Γ x v (w r)))) := by
  rw [Covariant.formula,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.tail_cons,Fin.update_cons_zero,Fin.cons_succ,Fin.cons_update,
    sub_add_eq_sub_sub]

end
end OnePatch.AllRanks
