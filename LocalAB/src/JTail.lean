import JDecay
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- An integrable majorant with room for any prescribed number of base
derivatives. All orders refer to the same ball. -/
theorem RapidBall.majorant {G : X → (Fin p → ℂ) → ℂ} {R : ℝ} (h : RapidBall G R)
    (n : ℕ) :
    ∃ M : X → ℝ, (∀ ξ, 0 ≤ M ξ) ∧ (∀ ξ, ∀ z ∈ ball 0 R, ‖G ξ z‖ ≤ M ξ) ∧
      Integrable (fun ξ => (1+‖ξ‖)^n * M ξ) := by
  let k := finrank ℝ X + 1
  obtain ⟨C,hC,hg⟩ := h (n+k)
  refine ⟨fun ξ => C / (1+‖ξ‖)^(n+k),fun _ => by positivity,?_,?_⟩
  · intro ξ z hz
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hg ξ z hz
  · have hi : Integrable (fun ξ : X => (1+‖ξ‖)^(-(k:ℝ))) :=
      integrable_one_add_norm (by unfold k; push_cast; linarith)
    refine (hi.const_mul C).congr ?_
    filter_upwards with ξ
    have hp : 0 < 1+‖ξ‖ := by positivity
    rw [rpow_neg hp.le,rpow_natCast,pow_add _ n k]
    field_simp
    ring

end
end OnePatch.Midpoint
