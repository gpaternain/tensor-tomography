import FourierInput
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Admissibility of physical Schwartz and compactly supported tests. -/
namespace OnePatch.Angular
open Real MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance 101] secondCountableTopologyEither_of_left

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]

def compactSlopeTest {u : E → H} (hu : ContDiff ℝ ∞ u) (hp : HasCompactSupport u) :
    𝓢(E,H) where
  toFun := u
  smooth' := hu
  decay' := by
    intro k n
    have hc : Continuous (iteratedFDeriv ℝ n u) :=
      hu.continuous_iteratedFDeriv (mod_cast le_top)
    have hs : HasCompactSupport (fun q => ‖q‖ ^ k * ‖iteratedFDeriv ℝ n u q‖) :=
      HasCompactSupport.mul_left (f := fun q => ‖q‖ ^ k)
        (hp.iteratedFDeriv (𝕜 := ℝ) n).norm
    obtain ⟨D,hD⟩ := hs.exists_bound_of_continuous ((continuous_norm.pow k).mul hc.norm)
    refine ⟨D, fun q => ?_⟩
    exact (Real.le_norm_self _).trans (hD q)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_schwartz_fourier (N : ℕ) (b j : ℝ) {s t κ : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ) (v : 𝓢(E,H)) :
    Integrable (fun x => ‖slopeWeight N κ s t b j x • 𝓕 v x‖ ^ 2) :=
  weighted_schwartz_integrable N b j hs ht hk (SchwartzMap.fourierTransformCLM ℂ v)

theorem weighted_compact_fourier (N : ℕ) (b j : ℝ) {s t κ : ℝ}
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {u : E → H} (hu : ContDiff ℝ ∞ u) (hp : HasCompactSupport u) :
    Integrable (fun x => ‖slopeWeight N κ s t b j x • 𝓕 u x‖ ^ 2) :=
  weighted_schwartz_fourier N b j hs ht hk (compactSlopeTest hu hp)

end
end OnePatch.Angular
