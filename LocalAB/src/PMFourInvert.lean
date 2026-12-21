import PMFourFull
import PMFourTime

/-! Time inversion with an arbitrary cutoff equal to one on the support of F. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


theorem spaceSynth_recovery (F : 𝓢(ℝ × X,ℂ))
    (h : ∀ t : ℝ, 1/4 ≤ |t| → ∀ k, F (t,k) = 0)
    (G : 𝓢(ℝ × X,ℂ))
    (hG : ∀ σ x, (∫ z : ℝ × X, phase (-z.1) σ * phase (-z.2) x * F z) = G (σ,x))
    (φ : ℝ → ℂ) (hφ : ∀ t : ℝ, |t| < 1/4 → φ t = 1) (t : ℝ) (x : X) :
    (∫ σ : ℝ, φ t * (phase t σ * G (σ,x))) =
       (jac (finrank ℝ ℝ):ℂ) * synthesis (fun k => F (t,k)) x := by
  have hs : synthesis (spaceSynth F x) = fun σ => G (σ,x) := by
    funext σ
    exact (spaceSynth_full F x σ).trans (hG σ x)
  have hi : Integrable (synthesis (spaceSynth F x)) := by
    obtain ⟨H,hH⟩ := affine_schwartz G (fun σ => (σ,x)) (ContinuousLinearMap.inl ℝ ℝ X)
      (0,x) (fun σ => by simp) (fun σ => norm_fst_le (σ,x))
    rw [hs,funext hH]
    exact H.integrable
  have hr := analysis_inversion (spaceSynth_cont F x) (spaceSynth_int F x) hi t
  rw [hs,analysis] at hr
  rw [integral_const_mul,hr]
  by_cases ht : |t| < 1/4
  · rw [hφ t ht,one_mul]
    rfl
  simp only [spaceSynth,h t (le_of_not_gt ht),synthesis,mul_zero,integral_zero]

end
end OnePatch.Angular.Calculus.Realization
