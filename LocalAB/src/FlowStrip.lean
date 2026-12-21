import Transport
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A parameterized family of trajectories produces the straightening
identity. The target open set and the coefficient are arbitrary. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Metric Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {U : Set E} {p : E} {X : E → E} {b : E → ℂ} {s : E → ℝ}

omit [FiniteDimensional ℝ Y] in
theorem inverse_velocity (χ : E ≃ₜ (ℝ × Y)) (hχ : ContDiff ℝ ∞ χ)
    (x : E) (h : HasDerivAt (fun t => χ.symm (t,(χ x).2)) (X x) (χ x).1) :
    fderiv ℝ χ x (X x) = (1,0) := by
  have h₁ := ((contDiff_infty_iff_fderiv.mp hχ).1 _).hasFDerivAt.comp_hasDerivAt _ h
  have h₂ : HasDerivAt (fun t : ℝ => (t,(χ x).2)) (1,0) (χ x).1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  simp only [Prod.mk.eta,Homeomorph.symm_apply_apply,Function.comp_def,
    Homeomorph.apply_symm_apply] at h₁
  exact h₁.unique h₂

theorem flow_strip (hu : U ∈ 𝓝 p) (hs : s p = 0)
    (hb : ContDiff ℝ ∞ b)
    (χ : E ≃ₜ (ℝ × Y)) (hχ : ContDiff ℝ ∞ χ) (hi : ContDiff ℝ ∞ χ.symm)
    (hs' : ∀ x, (χ x).1 = s x)
    (h : ∀ᶠ x in 𝓝 p, HasDerivAt (fun t => χ.symm (t,(χ x).2)) (X x) (χ x).1) :
    Nonempty (Transport.Box Y U X b s p) := by
  have ht : Tendsto χ.symm (𝓝 (χ p)) (𝓝 p) := by
    simpa using (χ.symm.continuous.tendsto (χ p))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually (Filter.inter_mem hu h))
  let r := ε/4
  let B := ball (χ p).2 r
  let ψ : ContDiffBump (χ p) := ⟨ε,2*ε,hε,by linarith⟩
  have hzero : (χ p).1 = 0 := (hs' p).trans hs
  have hr : 0 < r := by unfold r; positivity
  have hball : Transport.strip (3*r) B ⊆ ball (χ p) ε := by
    intro y hy
    rw [mem_ball, Prod.dist_eq, max_lt_iff,hzero, Real.dist_eq, sub_zero, abs_lt]
    have hr' : 3*r < ε := by unfold r; linarith
    exact ⟨⟨lt_trans (neg_lt_neg hr') hy.1.1,lt_trans hy.1.2 hr'⟩,
      lt_trans (mem_ball.mp hy.2) (by unfold r; linarith)⟩
  have hj (x : E) (hx : χ x ∈ Transport.strip (3*r) B) :
      x ∈ U ∧ HasDerivAt (fun t => χ.symm (t,(χ x).2)) (X x) (χ x).1 := by
    have he := hsub (hball hx)
    simpa only [mem_setOf_eq,mem_inter_iff,Homeomorph.symm_apply_apply] using he
  let c := fun y => ψ y • b (χ.symm y)
  refine ⟨⟨χ,hχ,hi,r,B,hr,isOpen_ball,?_,fun x hx => (hj x hx).1,
    fun x hx => inverse_velocity χ hχ x (hj x hx).2,fun x _ => hs' x,
    c,?_,ψ.contDiff.smul (hb.comp hi),?_⟩⟩
  · exact ⟨by rw [hzero]; exact ⟨neg_lt_zero.mpr hr,hr⟩,mem_ball_self hr⟩
  · intro x hx
    have he := ψ.one_of_mem_closedBall (ball_subset_closedBall (hball hx))
    simp only [c,he,one_smul,Homeomorph.symm_apply_apply]
  · exact ψ.hasCompactSupport.smul_right

end
end OnePatch.Physical.Geometry.Contour
