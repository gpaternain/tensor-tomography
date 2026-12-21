import RNear
import RLocalConclusion
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 610000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 180000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

variable {w} {U : (Family E Ψ)ˣ} {u : Test E} {K C c : ℝ}

theorem Separator.local_decay (hw : Separator U w)
    (f : Test E) (h : LaplacianBounds w u K C) (hA : 2*C ≤ w.A^2) (hc : 24 ≤ c*w.A)
    (R : Test E → ℝ) (hR : ∀ x y, R (x+y) ≤ R x + R y)
    (hn : ∀ y, R y ≤ ‖y‖)
    (hr : ∀ y, Real.exp (c*s w) * R y ≤ ‖action w (U.val : Family E Ψ) y‖)
    (hv : action w (U.val : Family E Ψ) (action w ((baseB E Ψ)^8) (f-u)) =
        action w ((baseB E Ψ)^8) (f-u)) :
    R (action w (filterOp E Ψ) f) ≤
      (K * localPrice w.A + (‖times (profile_temp w.A) f‖ + K*(w.A^2 + 2*C)^8) *
        ((2:ℝ)^16 * (Nat.factorial 16 : ℝ))) * (1/4)^w.N := by
  have hk := h.pref
  exact hw.local_polynomial f h hA hc (P := K*(w.A^2 + 2*C)^8)
    (by positivity) h.eighth R hR hn hr hv

end
end OnePatch.Angular.Calculus.Realization
