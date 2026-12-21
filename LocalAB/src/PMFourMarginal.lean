import PMFourInvert
import PMIntegrate

/-! Partial Fourier synthesis with a time slab. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 7000

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]


section
local instance : MeasurableSpace (WithLp 2 (ℝ × X)) := borel _
local instance : BorelSpace (WithLp 2 (ℝ × X)) := ⟨rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem marginal_pair (F : 𝓢((ℝ × X) × ℝ,ℂ)) :
    ∃ G : 𝓢(ℝ × X,ℂ), ∀ y, (∫ s : ℝ, F (y,s)) = G y := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (e.prod (ContinuousLinearEquiv.refl ℝ ℝ)) F
  obtain ⟨g,hg⟩ := marginal_schwartz f
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.symm g,?_⟩
  intro y
  change _ = g (e.symm y)
  rw [← hg]
  simp [f]
end


end
end OnePatch.Angular.Calculus.Realization
