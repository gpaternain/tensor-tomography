import PMJet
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

/-- Joint compactness in the scale and all physical variables makes the
vertical bounds uniform. The radius is kept as a factor of the multiplier. -/
theorem JetFamily.vertical {a : ℝ → (ℝ × E) × E → ℝ} {P : Family E Ψ}
    (ha : JetFamily a)
    (hP : ∀ w, ScalarAction w P (fun y q => w.radius * a w.radius (y,q))) :
    Vertical (scale E Ψ) 0 1 P := by
  obtain ⟨S,hS,b⟩ := ha.reflected_bounds
  refine ScalarAction.vertical (d := 0) (r := 1)
    (f := fun w y q => w.radius * a w.radius (y,q))
    (c := fun _ _ => 0)
    (a := fun w y q => w.radius • reflected (curry (a w.radius)) y q) hP ?_ ?_ hS ?_
  · intro w y q
    simp only [zero_add,pow_zero,Complex.ofReal_one,one_mul,Complex.real_smul,
      Complex.ofReal_mul,reflected,Function.curry]
  · intro w
    have h := ha.at_scale w.radius
    have hd := (reflected_of_compact (a := curry (a w.radius)) h.smooth h.compact).1
    simp only [zero_add]
    exact stronglyMeasurable_const.smul hd.continuous.stronglyMeasurable
  · intro m
    obtain ⟨B,hB,hb⟩ := b m
    refine ⟨B,Eventually.of_forall fun w => Eventually.of_forall fun y => ?_⟩
    obtain ⟨hs,hc,hj⟩ := hb w.radius y
    rw [pow_one,norm_zero]
    refine ⟨mul_nonneg hB w.positive.le,hs.const_smul _,
      (tsupport_smul_subset_right (fun _ => w.radius) (reflected (curry (a w.radius)) y)).trans hc,?_⟩
    intro n hn q _
    rw [iteratedFDeriv_const_smul_apply'
      (hs.of_le (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))).contDiffAt]
    refine (norm_smul_le w.radius (iteratedFDeriv ℝ n (reflected (Function.curry (a w.radius)) y) q)).trans ?_
    rw [Real.norm_of_nonneg w.positive.le,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hj n hn q) w.positive.le

end
end OnePatch.Angular.Calculus.Realization
