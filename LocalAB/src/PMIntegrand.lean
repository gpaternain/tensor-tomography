import PMCut
import PMOscillatory

/-! Joint Schwartz control for inversion in the time frequency. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200


theorem time_integrand {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (G : 𝓢(ℝ × X,ℂ)) :
    ∃ (φ : ℝ → ℂ) (H : 𝓢((ℝ × X) × ℝ,ℂ)), (∀ t : ℝ, |t| < 1/4 → φ t = 1) ∧
      ∀ t x σ, H ((t,x),σ) = φ t * (phase t σ * G (σ,x)) := by
  let L := (ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ (ℝ × X) ℝ)
  let M := ContinuousLinearMap.snd ℝ (ℝ × X) ℝ
  let P := M.prod ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ (ℝ × X) ℝ))
  have h : ∀ x, ‖x‖ ≤ max ‖L x‖ ‖P x‖ := by
    rintro ⟨⟨t,x⟩,σ⟩
    change ‖((t,x),σ)‖ ≤ max ‖t‖ ‖(σ,x)‖
    simp only [Prod.norm_def,max_assoc,max_comm ‖σ‖ ‖x‖,le_refl]
  obtain ⟨Z,hz⟩ := cutoff_projection G L P h
  refine ⟨fun t => (collar t : ℂ),
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ).flip (phase_temp L M) Z,?_,?_⟩
  · intro t ht
    change (collar t : ℂ) = 1
    rw [collar.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall,Real.dist_eq,collar] using ht.le),Complex.ofReal_one]
  · intro t x σ
    change phase t σ * Z ((t,x),σ) = _
    rw [hz,Complex.real_smul]
    exact mul_left_comm _ _ _

end
end OnePatch.Angular.Calculus.Realization
