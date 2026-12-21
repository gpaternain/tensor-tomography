import PMUnits

/-! Physical multiplication by a function of the base commutes with every
spectral multiplier independent of the base frequency. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} {P Q : Family E Ψ} {U : (Family E Ψ)ˣ}


theorem ScalarAction.base_spectrum {w : Setting Ψ} {a : ℝ × E → ℝ}
    (h : ScalarAction w Q (fun y _ => a y)) (v : Test E) (y : ℝ × E) (η : E) :
    basePhysical (action w Q v) y η = (a y : ℂ) * basePhysical v y η := by
  have he : physical (action w Q v) y = fun q => (a y : ℂ) * physical v y q :=
    funext (h v y)
  rw [← physical_analysis,he,analysis_const,physical_analysis]

theorem Acts.base_spectrum {b : Setting Ψ → ℝ → E → ℝ}
    (h : Acts P (fun w z => b w z.1 z.2.2)) (w : Setting Ψ)
    (v : Test E) (y : ℝ × E) (η : E) :
    basePhysical (action w P v) y η = (b w y.1 η : ℂ) * basePhysical v y η := by
  have he : (fun ξ => rep (action w P v) (y.1,ξ,η)) =
      fun ξ => (b w y.1 η : ℂ) * rep v (y.1,ξ,η) := by
    funext ξ
    rw [h w v (y.1,ξ,η),Complex.real_smul]
  unfold basePhysical
  rw [he,synthesis_const,mul_left_comm]

theorem Acts.commute_base {b : Setting Ψ → ℝ → E → ℝ}
    (h : Acts P (fun w z => b w z.1 z.2.2))
    {a : Setting Ψ → ℝ × E → ℝ}
    (ha : ∀ w, ScalarAction w Q (fun y _ => a w y)) : P * Q = Q * P := by
  apply action_ext
  intro w v
  apply physical_injective
  change physical (action w P (action w Q v)) = physical (action w Q (action w P v))
  funext y q
  have he : basePhysical (action w P (action w Q v)) y =
      basePhysical (action w Q (action w P v)) y := by
    funext η
    rw [h.base_spectrum,(ha w).base_spectrum,(ha w).base_spectrum,h.base_spectrum,
      mul_left_comm]
  rw [physical,he,physical]

theorem ScalarAction.commute_filter {a : Setting Ψ → ℝ × E → ℝ}
    (ha : ∀ w, ScalarAction w Q (fun y _ => a w y)) :
    filterOp E Ψ * Q = Q * filterOp E Ψ :=
  Acts.commute_base (b := fun w t η => spectral w (t,0,η)) filter_acts ha

theorem ScalarAction.commute_recover {a : Setting Ψ → ℝ × E → ℝ}
    (ha : ∀ w, ScalarAction w Q (fun y _ => a w y)) :
    recoverOp E Ψ * Q = Q * recoverOp E Ψ :=
  Acts.commute_base (b := fun w t η => reciprocal w (t,0,η)) recover_acts ha

theorem ScalarAction.filter_conjugate {a : Setting Ψ → ℝ × E → ℝ}
    (ha : ∀ w, ScalarAction w Q (fun y _ => a w y)) :
    filterOp E Ψ * Q * recoverOp E Ψ = Q := by
  rw [ScalarAction.commute_filter ha,mul_assoc,filter_unit.1,mul_one]

end
end OnePatch.Angular.Calculus.Realization
