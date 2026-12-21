import PMThree
import FourierProduct

/-! A frequency probe for a localized L² family. Its norm is independent
of the frequency. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

theorem fourier_probe {χ : X → ℂ} (hs : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ (A : X → Lp ℂ 2 (volume : Measure X) →L[ℂ] ℂ) (C : ℝ), 0 < C ∧
      (∀ ξ v, ‖A ξ v‖ ≤ C * ‖v‖) ∧
      (∀ ξ v, A ξ v = 𝓕 (fun x => χ x * v x) ξ) ∧
      (∀ v, Continuous (fun ξ => A ξ v)) := by
  let v : Lp ℂ 2 (volume : Measure X) := (hs.memLp_of_hasCompactSupport hc).toLp χ
  let f := fun ξ x : X => conj (Complex.exp ((↑(-2 * π * ⟪x,ξ⟫) * Complex.I)) * χ x)
  have hf (ξ : X) : MemLp (f ξ) 2 volume := by
    apply Continuous.memLp_of_hasCompactSupport
    · unfold f
      apply Continuous.star
      fun_prop
    · refine hc.mono ?_
      intro x hx he
      exact hx (by simp [f,he])
  let w := fun ξ => (hf ξ).toLp (f ξ)
  let A := fun ξ => innerSL ℂ (w ξ)
  have hw (ξ : X) : ‖w ξ‖ = ‖v‖ := by
    unfold w v
    rw [Lp.norm_toLp,Lp.norm_toLp]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards with x
    simp [f,norm_mul,Complex.norm_exp]
  have eq (ξ : X) (u : Lp ℂ 2 (volume : Measure X)) :
      A ξ u = 𝓕 (fun x => χ x * u x) ξ := by
    rw [fourierIntegral_eq',show A ξ u = _ from innerSL_apply ℂ (w ξ) u,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hf ξ).coeFn_toLp] with x hx
    unfold w
    rw [hx,RCLike.inner_apply']
    simp [f,mul_assoc]
  refine ⟨A,‖v‖+1,by positivity,?_,eq,?_⟩
  · intro ξ u
    exact (norm_inner_le_norm (𝕜 := ℂ) (w ξ) u).trans
      (mul_le_mul_of_nonneg_right (by rw [hw]; linarith) (norm_nonneg _))
  · intro u
    simp_rw [eq]
    apply OnePatch.Angular.fourier_continuous
    have hg : MemLp (fun x => conj (χ x)) 2 volume :=
      hs.star.memLp_of_hasCompactSupport (hc.mono (by
        intro x hx he
        exact hx (by simp [he])))
    refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp _) u).congr ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [RCLike.inner_apply',hx]
    simp

end
end OnePatch.Midpoint
