import PMUnits
import PMBase
import MDPhysical

/-! Commutators with multiplication in spatial and slope coordinates.
Both operators represent the negative directional derivative. -/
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


variable {w : Setting Ψ} {a : ℝ × E → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [FiniteDimensional ℝ E] in
theorem derivative_along {f : E → ℝ} {x : E} (h : DifferentiableAt ℝ f x) (b : E) :
    HasDerivAt (fun r : ℝ => f (x + r • b)) (fderiv ℝ f x b) 0 := by
  have hl : HasDerivAt (fun r : ℝ => x + r • b) b 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

private theorem scalar_bracket_at (h : ScalarAction w Q a) (v : Test E)
    (y : ℝ × E) (q : E) {c : ℝ}
    (he : -physical (action w P (action w Q v)) y q =
      (c:ℂ) * physical v y q + (a y q:ℂ) * -physical (action w P v) y q) :
    physical (action w (bracket P Q) v) y q = ((-c:ℝ):ℂ) * physical v y q := by
  change physical (action w P (action w Q v) - action w Q (action w P v)) y q = _
  rw [physical_sub,Pi.sub_apply,Pi.sub_apply,h,Complex.ofReal_neg]
  have hh := congrArg Neg.neg he
  rw [neg_neg] at hh
  rw [hh]
  ring

theorem ScalarAction.bracket_slope (h : ScalarAction w Q a)
    (ha : ∀ y, Differentiable ℝ (a y)) (i : Index E) :
    ScalarAction w (bracket (dirs etaProj i) Q)
      (fun y q => -fderiv ℝ (a y) q (stdOrthonormalBasis ℝ E i)) := by
  intro v y q
  have hd := physical_direction w i (action w Q v) y q
  simp_rw [h v y] at hd
  have ht := (derivative_along (ha y q) (stdOrthonormalBasis ℝ E i)).ofReal_comp.mul
    (physical_direction w i v y q)
  apply scalar_bracket_at h
  simpa only [zero_smul,add_zero] using hd.unique ht

theorem ScalarAction.bracket_base (h : ScalarAction w Q a)
    (ha : ∀ t q, Differentiable ℝ (fun x => a (t,x) q)) (i : Index E) :
    ScalarAction w (bracket (dirs xiProj i) Q)
      (fun y q => -fderiv ℝ (fun x => a (y.1,x) q) y.2 (stdOrthonormalBasis ℝ E i)) := by
  intro v y q
  have hd := physical_base w i (action w Q v) y.1 y.2 q
  simp_rw [h v] at hd
  have ht := (derivative_along (ha y.1 q y.2) (stdOrthonormalBasis ℝ E i)).ofReal_comp.mul
    (physical_base w i v y.1 y.2 q)
  apply scalar_bracket_at h
  simpa only [zero_smul,add_zero] using hd.unique ht

end
end OnePatch.Angular.Calculus.Realization
