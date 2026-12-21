import PMCommuteTime
import PMCommuteDeriv
import PMFlowBracket
import PMVerticalConstants

/-! Smooth scalar coefficients depending only on time, multiplied by a power
of the large scale. The vertical estimate uses only the closed time slab.
The transport bracket differentiates the scalar, retaining the scale. -/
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

variable {d : ℕ}

def TimeTerm (d : ℕ) (P : Family E Ψ) : Prop :=
  ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ ∀ w, ScalarAction w P (fun y _ => s w ^ d * b y.1)

theorem ScalarAction.time_acts {a : Setting Ψ → ℝ → ℝ}
    (h : ∀ w, ScalarAction w P (fun y _ => a w y.1)) : Acts P (fun w z => a w z.1) := by
  rintro w v ⟨t,ξ,η⟩
  have he : slopeData (physical (action w P v)) t η =
      fun x => (a w t : ℂ) * slopeData (physical v) t η x := by
    funext x
    rw [slopeData,slopeData,physical_analysis,physical_analysis,
      (h w).base_spectrum (a := fun y => a w y.1)]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jac_pos (finrank ℝ E))).ne')
  rw [← (matches_physical _).eq,he,analysis_const,(matches_physical v).eq,
    Complex.real_smul,mul_left_comm]

theorem TimeTerm.vertical (h : TimeTerm d P) : Vertical (scale E Ψ) d 0 P := by
  obtain ⟨b,hb,hP⟩ := h
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -(1/4:ℝ)) (b := 1/4)).exists_bound_of_continuousOn
    hb.continuous.continuousOn
  refine Acts.vertical_bounded E Ψ (d := d)
    (ScalarAction.time_acts (a := fun w t => s w ^ d * b t) hP) (le_max_right C 0) ?_
  intro w z hz
  have hs : 0 ≤ s w ^ d := pow_nonneg (zero_le_one.trans (s_one w)) _
  rw [abs_mul,abs_of_nonneg hs,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hs
  rw [← Real.norm_eq_abs]
  exact (hC z.1 (abs_le.mp hz)).trans (le_max_left _ _)

theorem TimeTerm.partial {i : ℕ} {X : Family E Ψ} (h : TimeTerm d P) (hd : Derivative i X) :
    TimeTerm d (bracket X P) := by
  obtain ⟨b,_,hP⟩ := h
  refine ⟨fun _ => 0,contDiff_const,?_⟩
  intro w
  cases hd with
  | slope k =>
    simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply,neg_zero,mul_zero] using
      (hP w).bracket_slope (fun _ => differentiable_const _) k
  | base k =>
    simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply,neg_zero,mul_zero] using
      (hP w).bracket_base (fun t _ => differentiable_const (s w ^ d * b t)) k

theorem TimeTerm.move (h : TimeTerm d P) : TimeTerm d (bracket P (transport E Ψ)) := by
  obtain ⟨b,hb,hP⟩ := h
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp hb
  refine ⟨fun t => -deriv b t,hc.neg,?_⟩
  intro w v y q
  have ha (z : ℝ × E) (r : E) :
      HasDerivAt (fun t : ℝ => s w ^ d * b (z.1+t)) (s w ^ d * deriv b z.1) 0 := by
    have hh := (hd z.1).hasDerivAt.comp_of_eq 0
      ((hasDerivAt_id' (0:ℝ)).const_add z.1) (by simp)
    simpa only [mul_one,Function.comp_def] using hh.const_mul (s w ^ d)
  rw [bracket,map_sub]
  change physical (action w P (action w (transport E Ψ) v) -
    action w (transport E Ψ) (action w P v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,hP w (action w (transport E Ψ) v),
    (hP w).transport_product (d := fun z _ => s w ^ d * deriv b z.1) ha]
  simp only [mul_neg,Complex.ofReal_neg]
  ring

theorem TimeTerm.clock : TimeTerm 0 (clockOp E Ψ) := by
  refine ⟨fun t => t,contDiff_id,fun w => ?_⟩
  simpa only [pow_zero,one_mul] using physical_clock (E := E) w

theorem TimeTerm.factor : TimeTerm 0 (expOp E Ψ) := by
  refine ⟨timeFactor,collar.contDiff.mul ((contDiff_id.pow 2).exp),fun w => ?_⟩
  simpa only [pow_zero,one_mul] using physical_exp (E := E) w

theorem TimeTerm.half : TimeTerm 0 (constantFamily (fun _ => 1/2) : Family E Ψ) := by
  refine ⟨fun _ => 1/2,contDiff_const,fun w => ?_⟩
  simpa only [pow_zero,one_mul] using physical_constant (E := E) (fun _ => 1/2) w

theorem TimeTerm.square : TimeTerm 2 (constantFamily (fun w => s w ^ 2) : Family E Ψ) := by
  refine ⟨fun _ => 1,contDiff_const,fun w => ?_⟩
  simpa only [mul_one] using physical_constant (E := E) (fun w => s w ^ 2) w

theorem TimeTerm.kappa : TimeTerm 2 (constantFamily gap : Family E Ψ) := by
  refine ⟨fun _ => 16^2 - 1,contDiff_const,fun w => ?_⟩
  simpa only [gap,mul_comm] using physical_constant (E := E) gap w

end
end OnePatch.Angular.Calculus.Realization
