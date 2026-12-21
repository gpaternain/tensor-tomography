import PMJetProduct
import PMJetBound
import PMTerms
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}

variable {A X m f : Family E Ψ} {a : ℝ → ℝ × E → ℝ} {χ : ℝ × E → ℝ}

theorem SprayMonomial.small_term (hm : SprayMonomial m f)
    (hX : ∀ w, ScalarAction w X (fun y q => χ (y.1,q)))
    (hA : ∀ w, ScalarAction w A (fun y _ => w.radius * a w.radius y))
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (has : ContDiff ℝ ∞ (uncurry a)) (hac : HasCompactSupport (uncurry a)) :
    SmallTerm (X * (A*m)) := by
  obtain ⟨p,hp,h⟩ := hm.smooth_symbol
  refine ⟨_,JetFamily.of_cutoff_mul hs hc has hac hp,fun w v y q => ?_⟩
  change physical (action w X (action w A (action w m v))) y q =
    Complex.ofReal (w.radius * (χ (y.1,q) * (a w.radius y * p q))) * physical v y q
  rw [hX w _ y q,hA w _ y q,h w v y q]
  push_cast
  ring

namespace SmallTerm

variable (hX : ∀ w, ScalarAction w X (fun y q => χ (y.1,q)))
    (hA : ∀ w, ScalarAction w A (fun y _ => w.radius * a w.radius y))
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (has : ContDiff ℝ ∞ (uncurry a)) (hac : HasCompactSupport (uncurry a))

include hX hA hs hc has hac

theorem cutoff_base : SmallTerm (X * A) := by
  simpa only [mul_one] using SprayMonomial.constant.small_term hX hA hs hc has hac

theorem cutoff_linear (i : Index E) : SmallTerm (X * A * sprayX i) := by
  rw [mul_assoc]
  exact (SprayMonomial.linear i).small_term hX hA hs hc has hac

theorem cutoff_quadratic (i j : Index E) :
    SmallTerm (X * A * sprayX i * sprayX j) := by
  rw [mul_assoc,mul_assoc X]
  exact (SprayMonomial.quadratic i j).small_term hX hA hs hc has hac

end SmallTerm

end
end OnePatch.Angular.Calculus.Realization
