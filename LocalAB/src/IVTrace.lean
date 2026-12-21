import IVDensity

/-! Trace in orthonormal coordinates and the derivative of the determinant. -/
namespace OnePatch.RankTwo
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7600

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) {g : Frame E}


theorem coord_trace_comm (A B : E →L[ℝ] E) :
    ∑ i, ⟪e i, A (B (e i))⟫ = ∑ i, ⟪e i, B (A (e i))⟫ := by
  have h (L : E →L[ℝ] E) (v w : E) :
      ⟪v, L w⟫ = ∑ i, ⟪e i,w⟫ * ⟪v,L (e i)⟫ := by
    conv_lhs => rw [← e.sum_repr' w]
    rw [map_sum,inner_sum]
    simp only [map_smul,real_inner_smul_right]
  refine (Finset.sum_congr rfl (fun i _ => h A (e i) (B (e i)))).trans ?_
  refine Eq.trans ?_ (Finset.sum_congr rfl (fun i _ => h B (e i) (A (e i)))).symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem coord_trace_conjugate (A : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    ∑ i, ⟪e i, B (e i)⟫ = ∑ i, ⟪e i, A.symm (B (A (e i)))⟫ := by
  have h := coord_trace_comm e A.toContinuousLinearMap (A.symm.toContinuousLinearMap.comp B)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h

theorem fixedDet_update [DecidableEq ι] (A : E ≃L[ℝ] E) (i : ι) (w : E) :
    fixedDet e (update (fun j => A (e j)) i w) =
      LinearMap.det A.toLinearEquiv.toLinearMap * ⟪e i,A.symm w⟫ := by
  let L := A.toLinearEquiv.toLinearMap
  have h : update (fun j => A (e j)) i w = L ∘ update (⇑e) i (A.symm w) := by
    rw [comp_update]
    change update (fun j => A (e j)) i w = update (fun j => A (e j)) i (A (A.symm w))
    rw [A.apply_symm_apply]
  rw [h]
  change e.toBasis.det (L ∘ update (⇑e) i (A.symm w)) = _
  rw [Basis.det_comp]
  congr 1
  let D := e.toBasis.det.toMultilinearMap.toLinearMap (⇑e) i
  change D (A.symm w) = _
  conv_lhs => rw [← e.sum_repr' (A.symm w)]
  rw [map_sum,Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul]
    have hi : D (e i) = 1 := by
      change e.toBasis.det (update (⇑e) i (e i)) = 1
      rw [update_eq_self]
      exact e.toBasis.det_self
    rw [hi,mul_one]
  · intro j _ hne
    rw [map_smul]
    have hj : D (e j) = 0 := by
      change e.toBasis.det (update (⇑e) i (e j)) = 0
      exact e.toBasis.det.map_eq_zero_of_eq _ (by rw [update_of_ne hne,update_self]) hne
    rw [hj,smul_zero]
  · intro hne
    exact False.elim (hne (Finset.mem_univ _))

include e in
theorem frameJacobian_deriv (hσ : ContDiff ℝ ∞ g.σ)
    {x : E} (A : E ≃L[ℝ] E) (hA : A.toContinuousLinearMap = g.σ x) (v : E) :
    fderiv ℝ (frameJacobian g) x v =
      frameJacobian g x * ∑ i, ⟪e i,A.symm ((fderiv ℝ g.σ x v) (e i))⟫ := by
  classical
  let B := fun (i : ι) (x : E) => g.σ x (e i)
  have db (i : ι) : DifferentiableAt ℝ (B i) x :=
    ((hσ.clm_apply contDiff_const).differentiable (by simp)) _
  have df := HasFDerivAt.multilinear_comp (fixedDet e) (fun i => (db i).hasFDerivAt)
  have he : HasFDerivAt (frameJacobian g) _ x := df.congr_of_eventuallyEq
    (Eventually.of_forall fun y => (fixedDet_eq e (g.σ y)).symm)
  rw [he.fderiv,ContinuousLinearMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have di : fderiv ℝ (B i) x v = (fderiv ℝ g.σ x v) (e i) := by
    have hc := ((hσ.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const (e i) x))
    rw [show fderiv ℝ (B i) x = _ from hc.fderiv]
    simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,di]
  change fixedDet e (update (fun j => g.σ x (e j)) i _) = _
  rw [frameJacobian,← hA]
  exact fixedDet_update e A i _

end
end OnePatch.RankTwo

