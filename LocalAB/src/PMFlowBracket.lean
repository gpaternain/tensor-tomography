import PMFlow
import PMUnits

/-! The scalar commutator with transport uses the direction (1,q)
and has a minus sign when the coefficient is the left operand. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {P : Family E Ψ} {a : ℝ × E → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem coefficient_transport_deriv (ha : ∀ y q, DifferentiableAt ℝ (fun z : ℝ × E => a z q) y)
    (y : ℝ × E) (q : E) :
    HasDerivAt (fun h : ℝ => a (y.1+h,y.2+h • q) q)
      (fderiv ℝ (fun z : ℝ × E => a z q) y (1,q)) 0 := by
  have hl : HasDerivAt (fun h : ℝ => (y.1+h,y.2+h • q)) (1,q) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).const_add y.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const q).const_add y.2)
  exact (ha y q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem ScalarAction.transport_product (hP : ScalarAction w P a) {d : ℝ × E → E → ℝ}
    (ha : ∀ y : ℝ × E, ∀ q, HasDerivAt (fun h : ℝ => a (y.1+h,y.2+h • q) q) (d y q) 0)
    (v : Test E) (y : ℝ × E) (q : E) :
    physical (action w (transport E Ψ) (action w P v)) y q =
      (d y q : ℂ) * physical v y q +
        (a y q : ℂ) * physical (action w (transport E Ψ) v) y q := by
  have hh := (ha y q).ofReal_comp.mul (physical_transport w v y.1 y.2 q)
  have hd := physical_transport w (action w P v) y.1 y.2 q
  simp_rw [hP v] at hd
  simpa only [zero_smul,add_zero] using hd.unique hh

theorem ScalarAction.bracket_transport (hP : ScalarAction w P a)
    (ha : ∀ y q, DifferentiableAt ℝ (fun z : ℝ × E => a z q) y) :
    ScalarAction w (bracket P (transport E Ψ))
      (fun y q => -fderiv ℝ (fun z : ℝ × E => a z q) y (1,q)) := by
  intro v y q
  rw [bracket,map_sub]
  change physical (action w P (action w (transport E Ψ) v) -
    action w (transport E Ψ) (action w P v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,hP (action w (transport E Ψ) v),
    hP.transport_product (coefficient_transport_deriv ha),Complex.ofReal_neg]
  ring

end
end OnePatch.Angular.Calculus.Realization
