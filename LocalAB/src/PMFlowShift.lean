import PMFlowBracket

/-! The exact logarithmic derivative of a physical exponential along
transport. No growth estimate is needed here. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {U : (Family E Ψ)ˣ}

theorem Multiplies.transport_action {w : Setting Ψ} {p : ℝ × E → E → ℝ}
    (hU : Multiplies w U p)
    (hp : ∀ y q, DifferentiableAt ℝ (fun z : ℝ × E => p z q) y) :
    ScalarAction w (U.inv * bracket (transport E Ψ) U.val)
      (fun y q => w.N * fderiv ℝ (fun z : ℝ × E => p z q) y (1,q)) := by
  let d := fun y : ℝ × E => fun q : E => w.N * fderiv ℝ (fun z : ℝ × E => p z q) y (1,q)
  let a := fun y q => exp (w.N * p y q)
  have ha : ScalarAction w U.val a := hU
  have hd (y : ℝ × E) (q : E) : HasDerivAt (fun h : ℝ => a (y.1+h,y.2+h • q) q)
      (a y q * d y q) 0 := by
    simpa only [zero_smul,add_zero] using
      ((coefficient_transport_deriv hp y q).const_mul (w.N:ℝ)).exp
  intro v y q
  have nz : (a y q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply mul_left_cancel₀ nz
  rw [← ha _ y q]
  change physical (action w (U.val * (U.inv * bracket (transport E Ψ) U.val)) v) y q = _
  rw [← mul_assoc,U.val_inv,one_mul,bracket,map_sub]
  change physical (action w (transport E Ψ) (action w U.val v) -
      action w U.val (action w (transport E Ψ) v)) y q =
    (a y q : ℂ) * ((d y q : ℂ) * physical v y q)
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,ha.transport_product hd,
    ha (action w (transport E Ψ) v),add_sub_cancel_right,Complex.ofReal_mul,mul_assoc]

theorem Multiplies.transport_shift {p : Setting Ψ → ℝ × E → E → ℝ} {D : Family E Ψ}
    (hU : ∀ w, Multiplies w U (p w))
    (hp : ∀ w y q, DifferentiableAt ℝ (fun z : ℝ × E => p w z q) y)
    (hD : ∀ w, ScalarAction w D
      (fun y q => w.N * fderiv ℝ (fun z : ℝ × E => p w z q) y (1,q))) :
    bracket (transport E Ψ) U.val = U.val * D := by
  have he := ScalarAction.unique (fun w => (hU w).transport_action (hp w)) hD
  rw [← he,← mul_assoc,U.val_inv,one_mul]

end
end OnePatch.Angular.Calculus.Realization
