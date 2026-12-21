import PMFourInverse

/-! Faithfulness of spatial synthesis on every fixed time slice. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


theorem synth_eq_zero (F : 𝓢(ℝ × X,ℂ)) (t : ℝ)
    (h : ∀ x, synthesis (fun k => F (t,k)) x = 0) (k : X) : F (t,k) = 0 := by
  obtain ⟨f,hf⟩ := affine_schwartz F (fun x => (t,x)) (ContinuousLinearMap.inr ℝ ℝ X)
    (t,0) (fun x => by simp) (fun x => norm_snd_le (t,x))
  have hz : synthesis f = 0 := by
    funext x
    simpa only [hf,Pi.zero_apply] using h x
  have hi := analysis_inversion f.continuous f.integrable (synthesis_integrable f) k
  rw [hz] at hi
  have hh : (jac (finrank ℝ X):ℂ) * f k = 0 := by
    rw [← hi]
    simp [analysis]
  rw [hf]
  exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr (jac_pos _).ne')

end
end OnePatch.Angular.Calculus.Realization
