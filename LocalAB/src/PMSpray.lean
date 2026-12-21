import PMShift
import PMPoly
import PMJetTerm
import PMCoordinate
import PMCommuteBase
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] {Ψ : ℝ → Type*}
variable {P Q : Family E Ψ} {U : (Family E Ψ)ˣ} {w : Setting Ψ}

theorem physical_monomial {p : ∀ ε, Ψ ε → ℝ × E → E → ℝ}
    {a : ℝ → ℝ × E → ℝ} {χ : ℝ × E → ℝ} {A X m f d : Family E Ψ}
    (hm : SprayMonomial m f) (hd : SprayTail d)
    (hX : ∀ w, ScalarAction w X (fun y q => χ (y.1,q)))
    (hA : ∀ w, ScalarAction w A (fun y _ => w.radius * a w.radius y))
    (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (has : ContDiff ℝ ∞ (uncurry a)) (hac : HasCompactSupport (uncurry a))
    (hu : ∀ w : Setting Ψ, Multiplies w U (p w.radius w.weight))
    (hp : ∀ ε ψ, CompactPhase (p ε ψ)) :
    SprayEstimate (physicalCoefficients E Ψ) (conjugate U) X (A*m*d) (A*f*d) :=
  hm.estimate (physical_shift hp hu) hd
    (ScalarAction.commute_filter (a := fun w y => w.radius * a w.radius y) hA)
    (fix U _ (ScalarAction.commute_weight (a := fun w y _ => w.radius * a w.radius y)
      (p := fun w => p w.radius w.weight) hA hu))
    (fun i => fix U _ (ScalarAction.commute_weight (a := fun _ _ q => ⟪sprayAxis i,q⟫)
      (p := fun w => p w.radius w.weight) (Q := sprayX i)
      (fun w => physical_coordinate w (sprayAxis i)) hu))
    (SmallTerm.cutoff_base hX hA hs hc has hac).coeff
    (fun i => (SmallTerm.cutoff_linear hX hA hs hc has hac i).coeff)
    (fun i j => (SmallTerm.cutoff_quadratic hX hA hs hc has hac i j).coeff)
    (hm.small_term hX hA hs hc has hac).coeff

end
end OnePatch.Angular.Calculus.Realization
