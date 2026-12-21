import KInput
import KBall
import KPotential

/-! Every boundary-vanishing potential has zero ray transform.
The converse needs only the geodesic equation along the chord. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric Glancing RayBall
open OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {F : E → E [×(k+1)]→L[ℝ] ℝ}

private theorem potential_chain {a : E → E [×k]→L[ℝ] ℝ} {g : Frame E} {p : ℝ → E × E}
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

theorem FramePotential.zero_data
    (P : FramePotential (metricFrame A U) (tensorInFrame (metricFrame A U) F))
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SmoothMetric A U) (hf : ContDiffOn ℝ ∞ F U) :
    ∀ z T, BoundaryChord A U z T → Iₘ A U F z T = 0 := by
  obtain ⟨a,_,ha,hzero,he⟩ := P
  intro z T h
  obtain ⟨h₀,hs,ht,hT,hin⟩ := h
  let σ := metricFrame A U
  let p := fun t => metricFlow A U (t,z)
  let c := fun t => (p t).1
  let b := fun t => diag (a (p t).1) (p t).2
  let f := fun t => diag (F (c t)) (deriv c t)
  have H := metricFlow_spec ho hu hA
  have hp : ContDiff ℝ ∞ p := H.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hc : ContDiff ℝ ∞ c := hp.fst
  have hb : Continuous b := (VelocityChart.tensor_diagonal_smooth ha).continuous.comp hp.continuous
  have start : p 0 = z := H.init z
  have closed (t : ℝ) (ht' : t ∈ Icc 0 T) : c t ∈ closedBall 0 1 := by
    rcases ht'.1.eq_or_lt with rfl | h₁
    · rw [show c 0 = z.1 from congrArg Prod.fst start]
      exact sphere_subset_closedBall h₀
    rcases ht'.2.eq_or_lt with rfl | h₂
    · exact sphere_subset_closedBall hT
    exact ball_subset_closedBall (hin t ⟨h₁,h₂⟩)
  have hi : ContinuousOn f (Icc 0 T) := by
    let D : E [×(k+1)]→L[ℝ] ((E [×(k+1)]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.id ℝ (E [×(k+1)]→L[ℝ] ℝ)).flipMultilinear
    have dv : Continuous (fun t => fun _ : Fin (k+1) => deriv c t) :=
      continuous_pi fun _ => hc.continuous_deriv (by simp)
    have hD : ContDiff ℝ ∞ D := ContinuousMultilinearMap.contDiff
      (𝕜 := ℝ) (ι := Fin (k+1)) (E := fun _ => E)
      (F := ((E [×(k+1)]→L[ℝ] ℝ) →L[ℝ] ℝ)) (n := ∞) D
    exact (hD.continuous.comp dv).continuousOn.clm_apply
      (hf.continuousOn.comp hc.continuous.continuousOn (fun t ht' => hu (closed t ht')))
  have hd (t : ℝ) (ht' : t ∈ Ioo 0 T) : HasDerivAt b (f t) t := by
    have hv : HasDerivAt p (geodesicField (leviFrame σ) (p t)) t :=
      (H.ode.self_of_nhds t z (closed t (Ioo_subset_Icc_self ht'))
        ((H.speed t z).trans hs)).self_of_nhds
    have hc' : HasDerivAt c (σ (p t).1 (p t).2) t := hv.fst
    have eq : f t = diag (tensorInFrame σ F (p t).1) (p t).2 := by
      rw [show f t = diag (F (c t)) (deriv c t) from rfl,hc'.deriv]
      rfl
    rw [eq,he (hin t ht')]
    exact potential_chain ha hv
  change (∫ t in (0:ℝ)..T, f t) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hb.continuousOn hd
    (hi.intervalIntegrable_of_Icc ht.le)]
  have hT' : (p T).1 ∈ sphere (0:E) 1 := hT
  simp [b,start,hzero _ h₀,hzero _ hT',diag]

/-- Characterization of the kernel of the tensor ray transform in positive
rank. The tensor is given in ball coordinates. The potential and its
symmetrized derivative are expressed in the same orthonormal frame. -/
theorem Iₘ_kernel_of_dim_ge_three (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (F x)) :
    (∀ z T, BoundaryChord A U z T → Iₘ A U F z T = 0) ↔
    ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ sphere (0:E) 1, a x = 0) ∧
      EqOn (tensorInFrame (metricFrame A U) F)
        (Covariant.ds (leviFrame (metricFrame A U)) a) (ball (0:E) 1) :=
  ⟨Iₘ_potential_of_dim_ge_three dim ho hu hA hf hs,
    fun h => FramePotential.zero_data h ho hu hA.toSmoothMetric hf⟩

end
end OnePatch.Physical.Geometry.Contour

