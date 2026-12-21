import PMFlowTime
import PMBase

/-! Directional derivative along a line in the extended physical space.
The direction in the base may be arbitrary. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

theorem physical_line_derivative (w : Setting Ψ) (v : Test E) (t : ℝ) (x q r : E) :
    HasDerivAt (fun h : ℝ => physical v (t+h,x+h • r) q)
      (physical (applyOp (diffOp (1,0,0)) v) (t,x) q -
        ∑ i, (⟪stdOrthonormalBasis ℝ E i,r⟫ : ℂ) * physical (action w (dirs xiProj i) v) (t,x) q) 0 := by
  obtain ⟨H,_,hH⟩ := physical_joint_schwartz v
  let b := stdOrthonormalBasis ℝ E
  let D := fderiv ℝ H (t,x,q)
  let L : E →L[ℝ] Phase E := (0 : E →L[ℝ] ℝ).prod
    ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E))
  have hd (a : ℝ) (u : E) :
      HasDerivAt (fun h : ℝ => physical v (t+h*a,x+h • u) q)
        (D (a,u,0)) 0 := by
    simp only [hH]
    have hh : HasDerivAt (fun h : ℝ => (t+h*a,x+h • u,q)) (a,u,0) 0 := by
      simpa only [one_mul,one_smul] using
        (((hasDerivAt_id' (0:ℝ)).mul_const a).const_add t).prodMk
          ((((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x).prodMk (hasDerivAt_const (0:ℝ) q))
    exact H.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh (by simp)
  have ht : D (1,0,0) = physical (applyOp (diffOp (1,0,0)) v) (t,x) q := by
    have h := hd 1 0
    simp only [mul_one,smul_zero,add_zero] at h
    exact h.unique (physical_time v t x q)
  have hx (i : Index E) :
      D (L (b i)) = -physical (action w (dirs xiProj i) v) (t,x) q := by
    have h := hd 0 (b i)
    simp only [mul_zero,add_zero] at h
    exact h.unique (physical_base w i v t x q)
  have hv : (1,r,(0:E)) = ((1,0,0) : Phase E) + L r := by simp [L]
  have h := hd 1 r
  rw [hv,map_add,ht] at h
  have hr : D (L r) = -∑ i, (⟪b i,r⟫ : ℂ) * physical (action w (dirs xiProj i) v) (t,x) q := by
    conv_lhs => rw [← b.sum_repr' r,map_sum,map_sum]
    simp only [map_smul,hx,smul_neg,Finset.sum_neg_distrib,Complex.real_smul]
  rw [hr,← sub_eq_add_neg] at h
  simpa only [mul_one] using h

end
end OnePatch.Angular.Calculus.Realization
