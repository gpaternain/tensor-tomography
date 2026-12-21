import PMDrift

/-! The first-order perturbation contributes only the derivative of the
phase to the commutator. In particular the zero order term cancels. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*} {w : Setting Ψ} {P Q χ : Family E Ψ}
    {g : ℝ × E → E → E} {a b c : ℝ × E → E → ℝ}

variable {p : ℝ × E → E → ℝ} {U : (Family E Ψ)ˣ}

theorem Multiplies.slope_product (hU : Multiplies w U p)
    (hp : ∀ y, Differentiable ℝ (p y)) (v : Test E) (y : ℝ × E) (q e : E) :
    fderiv ℝ (physical (action w U.val v) y) q e =
      (exp (w.N * p y q) : ℂ) * (((w.N * fderiv ℝ (p y) q e : ℝ) : ℂ) * physical v y q +
        fderiv ℝ (physical v y) q e) := by
  have hl : HasDerivAt (fun h : ℝ => q + h • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add q)
  have hv (u : Test E) := (physical_slope_diff u y q).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h := ((derivative_along (hp y q) e).const_mul (w.N:ℝ)).exp.ofReal_comp.mul (hv v)
  have h' := hv (action w U.val v)
  change HasDerivAt (fun r : ℝ => physical (action w U.val v) y (q+r • e)) _ _ at h'
  have he : (fun r : ℝ => physical (action w U.val v) y (q+r • e)) =
      (fun r : ℝ => (exp (w.N * p y (q+r • e)) : ℂ) * physical v y (q+r • e)) :=
    funext fun r => hU v y (q+r • e)
  rw [he] at h'
  rw [h'.unique h]
  simp only [Function.comp_apply,zero_smul,add_zero,Complex.ofReal_mul,mul_assoc,mul_add]

theorem DriftAction.perturbation_shift (hP : DriftAction w P g b)
    (hU : Multiplies w U p) (hp : ∀ y, Differentiable ℝ (p y)) :
    ScalarAction w (U.inv * bracket P U.val)
      (fun y q => w.N * fderiv ℝ (p y) q (g y q)) := by
  intro v y q
  have ha : ScalarAction w U.val (fun y q => exp (w.N*p y q)) := hU
  have nz : (exp (w.N*p y q) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  apply mul_left_cancel₀ nz
  rw [← ha _ y q]
  change physical (action w (U.val * (U.inv * bracket P U.val)) v) y q = _
  rw [← mul_assoc,U.val_inv,one_mul,bracket,map_sub]
  change physical (action w P (action w U.val v) - action w U.val (action w P v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,hP (action w U.val v),ha (action w P v),
    hU.slope_product hp,ha v,hP v]
  ring

def driftPhase (c : ℝ × E → E → ℝ) (g : ℝ × E → E → E) (p : ℝ × E → E → ℝ)
    (y : ℝ × E) (q : E) : ℝ :=
  fderiv ℝ (fun z : ℝ × E => p z q) y (1,q) + c y q * fderiv ℝ (p y) q (g y q)

theorem DriftAction.shift (hP : DriftAction w P g b) (hχ : ScalarAction w χ c)
    (hU : Multiplies w U p)
    (ht : ∀ y q, DifferentiableAt ℝ (fun z : ℝ × E => p z q) y)
    (hq : ∀ y, Differentiable ℝ (p y)) :
    ScalarAction w (U.inv * bracket (transport E Ψ + χ * P) U.val)
      (fun y q => w.N * driftPhase c g p y q) := by
  have e : bracket (transport E Ψ + χ * P) U.val =
      bracket (transport E Ψ) U.val + bracket (χ * P) U.val := by
    rw [bracket,bracket,bracket,add_mul,mul_add]
    abel
  intro v y q
  rw [e,mul_add,map_add]
  change physical (action w (U.inv * bracket (transport E Ψ) U.val) v +
    action w (U.inv * bracket (χ * P) U.val) v) y q = _
  rw [physical_add,Pi.add_apply,Pi.add_apply,hU.transport_action ht,
    (hP.scalar hχ).perturbation_shift hU hq]
  simp only [driftPhase,map_smul,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_add]
  ring

end
end OnePatch.Angular.Calculus.Realization
