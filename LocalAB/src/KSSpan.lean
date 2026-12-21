import KConverse

/-! Along a lifted chord the derivative of the square of a tensor
evaluation is twice the product of the evaluation and its derivative. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric Glancing RayBall
open OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ}

theorem tensor_potential_chain {a : E → E [×k]→L[ℝ] ℝ} {g : Frame E} {p : ℝ → E × E}
    (ha : ContDiff ℝ ∞ a) {t : ℝ} (hp : HasDerivAt p (geodesicField g (p t)) t) :
    HasDerivAt (fun s => diag (a (p s).1) (p s).2)
      (diag (Covariant.ds g a (p t).1) (p t).2) t := by
  rw [Covariant.ds,Symmetrize.diagonal]
  have hd := ((ha.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hp.fst
  have hv : HasDerivAt (fun s => (p s).2) (geodesicField g (p t)).2 t := hp.snd
  have h := (hd.hasFDerivAt.linear_multilinear_comp (fun _ : Fin k => hv.hasFDerivAt)
    (ContinuousLinearMap.id ℝ (Covariant.T E k))).hasDerivAt
  unfold diag
  rw [Covariant.formula]
  simp only [geodesicField,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,one_smul,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.one_apply,map_neg,
    Finset.sum_neg_distrib,← sub_eq_add_neg] at h
  exact h

theorem tensor_square_chain {a : E → E [×k]→L[ℝ] ℝ} {g : Frame E} {p : ℝ → E × E}
    (ha : ContDiff ℝ ∞ a) {t : ℝ} (hp : HasDerivAt p (geodesicField g (p t)) t)
    {c : ℝ} (h : diag (Covariant.ds g a (p t).1) (p t).2 = c) :
    HasDerivAt (fun s => diag (a (p s).1) (p s).2 * diag (a (p s).1) (p s).2)
      (diag ((2 * c) • a (p t).1) (p t).2) t := by
  let b := fun s => diag (a (p s).1) (p s).2
  have hb' : HasDerivAt b c t := by
    rw [← h]
    exact tensor_potential_chain ha hp
  have eq : diag ((2 * c) • a (p t).1) (p t).2 = c * b t + b t * c := by
    change 2 * c * b t = _
    ring
  rw [eq]
  exact hb'.mul hb'

/-- If the derivative of a boundary-vanishing tensor on the unit
bundle is a scalar, twice its product with that scalar has zero data. -/
theorem tensor_square_zero_data {g : Frame E} {a : E → E [×k]→L[ℝ] ℝ} {f : E → ℝ}
    {φ : ℝ × (E × E) → E × E} (H : GlobalFlow g φ) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ x ∈ sphere (0:E) 1, a x = 0) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 → diag (Covariant.ds g a x) v = f x) :
    TensorZeroData φ (fun x => (2 * f x) • a x) := by
  intro z _ hv l r span
  let p := fun t => φ (t,z)
  let b := fun t => diag (a (p t).1) (p t).2
  let F := fun x => (2 * f x) • a x
  let B := fun t => diag (F (p t).1) (p t).2
  have hp : Continuous p := H.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hc : Continuous b := (VelocityChart.tensor_diagonal_smooth ha).continuous.comp hp
  have hF : ContDiff ℝ ∞ F := (contDiff_const.mul hf).smul ha
  have hi : Continuous B := (VelocityChart.tensor_diagonal_smooth hF).continuous.comp hp
  have hd (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt (fun s => b s * b s) (B t) t := by
    have speed : ‖(p t).2‖ = 1 := (H.speed t z).trans hv
    have ode : HasDerivAt p (geodesicField g (p t)) t :=
      (H.ode.self_of_nhds t z (span.closed t (Ioo_subset_Icc_self ht)) speed).self_of_nhds
    exact tensor_square_chain ha ode (h _ (span.2.2.2.2 t ht) _ speed)
  change (∫ t in l..r, B t) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (span.1.trans span.2.1).le
    (hc.mul hc).continuousOn hd (hi.intervalIntegrable _ _)]
  have hl : a (p l).1 = 0 := hb _ span.2.2.1
  have hr : a (p r).1 = 0 := hb _ span.2.2.2.1
  simp [b,hl,hr,diag]

/-- Compare two primitives on the incoming subinterval of a maximal
chord. The transport equations are only required in the open ball. -/
theorem tensor_square_eq {g : Frame E} {a : E → E [×1]→L[ℝ] ℝ}
    {b : E → E [×0]→L[ℝ] ℝ} {f : E → ℝ} {φ : ℝ × (E × E) → E × E}
    (H : GlobalFlow g φ) (esc : Escapes φ) (bd : StrictBoundary g ballFunction (ball (0:E) 1))
    (ha : ContDiff ℝ ∞ a) (ha0 : ∀ x ∈ sphere (0:E) 1, a x = 0)
    (hb : ContDiff ℝ ∞ b) (hb0 : ∀ x ∈ sphere (0:E) 1, b x = 0)
    (h : ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 → diag (Covariant.ds g a x) v = f x)
    (he : ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 →
      diag (Covariant.ds g b x) v = diag ((2 * f x) • a x) v) :
    ∀ x ∈ ball (0:E) 1, ∀ v : E, ‖v‖ = 1 → diag (a x) v ^ 2 = diag (b x) v := by
  obtain ⟨_,travel'⟩ := travel H.smooth.continuous H.init esc bd
  intro x hx v hv
  let z := (x,v)
  obtain ⟨l,r,_,_,span⟩ := travel' (⟨x,hx⟩,⟨v,hv⟩)
  change Span φ z l r at span
  let p := fun t => φ (t,z)
  let A := fun t => diag (a (p t).1) (p t).2
  let B := fun t => diag (b (p t).1) (p t).2
  let D := fun t => A t * A t - B t
  have hp : Continuous p := H.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have ca : Continuous A := (VelocityChart.tensor_diagonal_smooth ha).continuous.comp hp
  have cb : Continuous B := (VelocityChart.tensor_diagonal_smooth hb).continuous.comp hp
  have hc : Continuous D := (ca.mul ca).sub cb
  have hd (t : ℝ) (ht : t ∈ Ioo l 0) : HasDerivAt D (0 : ℝ) t := by
    have ht' : t ∈ Ioo l r := ⟨ht.1,ht.2.trans span.2.1⟩
    have hi : (p t).1 ∈ ball (0:E) 1 := span.2.2.2.2 t ht'
    have speed : ‖(p t).2‖ = 1 := (H.speed t z).trans hv
    have ode : HasDerivAt p (geodesicField g (p t)) t :=
      (H.ode.self_of_nhds t z (span.closed t (Ioo_subset_Icc_self ht')) speed).self_of_nhds
    have d := (tensor_square_chain ha ode (h _ hi _ speed)).sub (tensor_potential_chain hb ode)
    rw [he _ hi _ speed,sub_self] at d
    exact d
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le span.1.le
    hc.continuousOn hd (continuous_const.intervalIntegrable _ _)
  have al : a (p l).1 = 0 := ha0 _ span.2.2.1
  have bl : b (p l).1 = 0 := hb0 _ span.2.2.1
  have p0 : p 0 = z := H.init z
  have left : D l = 0 := by simp [D,A,B,al,bl,diag]
  rw [left,sub_zero] at int
  have right : D 0 = 0 := int.symm.trans (by simp)
  simpa only [D,A,B,p0,z,pow_two] using sub_eq_zero.mp right

end
end OnePatch.Physical.Geometry.Contour
