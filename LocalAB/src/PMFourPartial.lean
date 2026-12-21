import PMFourMarginal
import PMIntegrand

/-! Synthesis and analysis in the spatial variable on a fixed time slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

theorem partial_synthesis (F : 𝓢(ℝ × X,ℂ))
    (h : ∀ t : ℝ, 1/4 ≤ |t| → ∀ k, F (t,k) = 0) :
    ∃ G : 𝓢(ℝ × X,ℂ), ∀ t x, synthesis (fun k => F (t,k)) x = G (t,x) := by
  obtain ⟨G,hG⟩ := pair_synthesis F
  obtain ⟨φ,H,hφ,hH⟩ := time_integrand G
  obtain ⟨J,hJ⟩ := marginal_pair H
  refine ⟨(jac (finrank ℝ ℝ):ℂ)⁻¹ • J,?_⟩
  intro t x
  rw [SchwartzMap.smul_apply,smul_eq_mul,← hJ]
  simp_rw [hH]
  rw [spaceSynth_recovery F h G hG φ hφ t x,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jac_pos _).ne')]


theorem partial_analysis (F : 𝓢(ℝ × X,ℂ))
    (h : ∀ t : ℝ, 1/4 ≤ |t| → ∀ k, F (t,k) = 0) :
    ∃ G : 𝓢(ℝ × X,ℂ), ∀ t x, analysis (fun k => F (t,k)) x = G (t,x) := by
  obtain ⟨G,hG⟩ := partial_synthesis F h
  let e := (ContinuousLinearEquiv.refl ℝ ℝ).prod (ContinuousLinearEquiv.neg ℝ : X ≃L[ℝ] X)
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e G,?_⟩
  intro t x
  change _ = G (t,-x)
  rw [← hG,synthesis_neg]

end
end OnePatch.Angular.Calculus.Realization
