import MPLQuad

/-! Fubini for the weighted quadratic identity. The unsquared L¹ hypothesis
is used to justify the two changes of order of integration. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem weighted_trace {f : (Fin p → ℝ) → H} (hf : Integrable f)
    {w : (Fin p → ℝ) → ℝ} (hw : Integrable w) (hp : ∀ x, 0 ≤ w x) :
    Integrable (fun x => w x * ‖bandIntegral f (realAngles x)‖^2) ∧
    (∫ x, w x * ‖bandIntegral f (realAngles x)‖^2) =
      ‖∫ y : (Fin p → ℝ) × (Fin p → ℝ),
        weightTransform w (y.1-y.2) * ⟪f y.2,f y.1⟫_ℂ ∂(volume.prod volume)‖ := by
  let q := fun x y => (w x : ℂ) * bandQuad f x y
  have hm : Integrable (Function.uncurry q) (volume.prod (volume.prod volume)) := by
    refine (hw.norm.mul_prod (hf.norm.mul_prod hf.norm)).mono' ?_ ?_
    · have hc : Continuous (fun z : (Fin p → ℝ) × (Fin p → ℝ) × (Fin p → ℝ) =>
          traceChar (z.2.1 - z.2.2) z.1) :=
        by simp only [traceChar,bandPhase_real]; fun_prop
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable.fst).mul
        (hc.aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.snd.snd.inner hf.aestronglyMeasurable.fst.snd))
    refine Eventually.of_forall fun z => ?_
    change ‖(w z.1 : ℂ) * bandQuad f z.1 z.2‖ ≤ ‖w z.1‖ * (‖f z.2.1‖ * ‖f z.2.2‖)
    rw [norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (bandQuad_bound _ _) (norm_nonneg _)
  have he (x : Fin p → ℝ) : (∫ y, q x y ∂(volume.prod volume)) =
      ((w x * ‖bandIntegral f (realAngles x)‖^2 : ℝ):ℂ) := by
    unfold q
    rw [integral_const_mul,bandQuad_identity hf,Complex.ofReal_mul]
  have he' (y : (Fin p → ℝ) × (Fin p → ℝ)) : (∫ x, q x y) =
      weightTransform w (y.1-y.2) * ⟪f y.2,f y.1⟫_ℂ := by
    simp only [q,bandQuad,← mul_assoc, integral_mul_const,weightTransform]
  have hn (x : Fin p → ℝ) : 0 ≤ w x * ‖bandIntegral f (realAngles x)‖^2 :=
    mul_nonneg (hp x) (sq_nonneg _)
  constructor
  · have ht := hm.integral_prod_left.norm
    simpa only [Function.uncurry,he,Complex.norm_real,Real.norm_of_nonneg (hn _)] using ht
  have ht := integral_integral_swap (f := q) hm
  simp_rw [he,he'] at ht
  rw [← ht,integral_complex_ofReal,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg hn)]

end
end OnePatch.Midpoint
