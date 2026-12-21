import PMVerticalFixed

/-! The support of a cutoff may grow arbitrarily with the weight. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Real
open scoped RealInnerProductSpace ContDiff ENat
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6400

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


theorem ScalarAction.vertical_count_free {a : ∀ ε, Ψ ε → (ℝ × E) × E → ℝ}
    {Q : Family E Ψ}
    (hQ : ∀ w, ScalarAction w Q (fun y q => w.N * a w.radius w.weight (y,q)))
    (hs : ∀ ε ψ, ContDiff ℝ ∞ (a ε ψ))
    (hc : ∀ ε ψ, HasCompactSupport (a ε ψ)) :
    Vertical (scale E Ψ) 1 1 Q := by
  let P : Family E Ψ := constantFamily (fun w => (w.N : ℝ)⁻¹) * Q
  have hP (w : Setting Ψ) : ScalarAction w P (curry (a w.radius w.weight)) := by
    intro v y q
    have hn : 0 < (w.N:ℝ) := by exact_mod_cast (show 0 < w.N from w.count)
    change physical (action w (constantFamily (fun w => (w.N : ℝ)⁻¹)) (action w Q v)) y q = _
    rw [constant_action,physical_smul,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,
      hQ w,← mul_assoc,← Complex.ofReal_mul,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
    rfl
  refine FourierData.Shift.vertical (F := fourier E Ψ) (act := action) ?_ physical_matched
  refine ⟨P,?_,?_⟩
  · intro b j
    choose K hK using fun ε ψ => compact_fixed_norm (Ψ := Ψ) (a := curry (a ε ψ))
      b j (hs ε ψ) (hc ε ψ)
    exact ⟨K,Eventually.of_forall fun w => hK _ _ w P (hP w)⟩
  · intro w v
    refine Eventually.of_forall fun z => ?_
    have hn : 0 < (w.N:ℝ) := by exact_mod_cast (show 0 < w.N from w.count)
    change ‖rep (action w Q v) z‖ ≤ (w.N:ℝ) *
      ‖rep (action w (constantFamily (fun w => (w.N : ℝ)⁻¹)) (action w Q v)) z‖
    rw [constant_action,map_smul,SchwartzMap.smul_apply,norm_smul,
      Real.norm_of_nonneg (by positivity),← mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]

end
end OnePatch.Angular.Calculus.Realization
