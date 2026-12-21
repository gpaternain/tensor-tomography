import PMFourPartial

/-! A spatial synthesis preimage with the original time support. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


theorem partial_inverse (F : 𝓢(ℝ × X,ℂ))
    (h : ∀ t : ℝ, 1/4 ≤ |t| → ∀ k, F (t,k) = 0) :
    ∃ G : 𝓢(ℝ × X,ℂ), (∀ t : ℝ, 1/4 ≤ |t| → ∀ k, G (t,k) = 0) ∧
      ∀ t x, synthesis (fun k => G (t,k)) x = F (t,x) := by
  obtain ⟨A,hA⟩ := partial_analysis F h
  refine ⟨(jac (finrank ℝ X):ℂ)⁻¹ • A,?_,?_⟩
  · intro t ht k
    simp only [SchwartzMap.smul_apply,smul_eq_mul,← hA,analysis,h t ht,mul_zero,integral_zero]
  intro t x
  obtain ⟨f,hf⟩ := affine_schwartz F (fun k => (t,k)) (ContinuousLinearMap.inr ℝ ℝ X)
    (t,0) (fun k => by simp) (fun k => norm_snd_le (t,k))
  obtain ⟨g,hg⟩ := affine_schwartz A (fun k => (t,k)) (ContinuousLinearMap.inr ℝ ℝ X)
    (t,0) (fun k => by simp) (fun k => norm_snd_le (t,k))
  have he : analysis f = ⇑g := by
    funext k
    rw [← hg,← hA]
    simp_rw [hf]
  have hi : Integrable (analysis f) := he.symm ▸ g.integrable
  simp only [SchwartzMap.smul_apply,smul_eq_mul,hg,synthesis_const]
  rw [← he,synthesis_inversion f.continuous f.integrable hi,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jac_pos _).ne'),hf]

end
end OnePatch.Angular.Calculus.Realization
