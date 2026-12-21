import PMVerticalCompact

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


theorem compact_fixed_norm (b j : ℤ) {a : ℝ × E → E → ℝ}
    (hs : ContDiff ℝ ∞ (uncurry a)) (hc : HasCompactSupport (uncurry a)) :
    ∃ K : ℝ, ∀ w : Setting Ψ, ∀ P : Family E Ψ, ScalarAction w P a → ∀ v,
      ‖(fourier E Ψ).lift w b j 0 (action w P v)‖ ≤ K * ‖(fourier E Ψ).lift w b j 0 v‖ := by
  let F := profileSlices Ψ (physical (E := E)) matches_physical physical_measurable physical_int
  obtain ⟨hd,ht⟩ := reflected_of_compact hs hc
  let S := Prod.snd '' tsupport (uncurry (reflected a))
  have hS : IsCompact S := ht.image continuous_snd
  let m := momentOrder E ((b:ℝ)+1/2) j
  obtain ⟨B,_,hjet⟩ := uniform_slope_jets hd ht m
  let K := slopeMultiplierSq ((b:ℝ)+1/2) j 0 B S
  have hK : 0 ≤ K := by unfold K slopeMultiplierSq; positivity
  refine ⟨Real.sqrt K,fun w P hP v => ?_⟩
  have hm : StronglyMeasurable (fun z : (ℝ × E) × E => (0:ℂ) + reflected a z.1 z.2) := by
    simp only [zero_add]
    exact hd.continuous.stronglyMeasurable
  have ha : ∀ᵐ y ∂volume, ‖(0:ℂ)‖ ≤ 0 ∧ ContDiff ℝ ∞ (reflected a y) ∧
      tsupport (reflected a y) ⊆ S ∧ ∀ n ≤ m, ∀ q ∈ S,
      ‖iteratedFDeriv ℝ n (reflected a y) q‖ ≤ B := by
    refine Eventually.of_forall fun y =>
      ⟨(norm_zero).le,hd.comp (contDiff_const.prodMk contDiff_id),
      closure_minimal ?_ hS.isClosed,fun n hn q _ => hjet y n hn q⟩
    intro q hq
    exact ⟨(y,q),subset_closure (show (y,q) ∈ support (uncurry (reflected a)) from hq),rfl⟩
  have h := (integrated_slope_multiplier (F.N w) ((b:ℝ)+1/2) j (c := fun _ => 0)
    (a := reflected a) (F.hk w) (F.hs w) F.ht (F.range w) hS hm ha
    (F.measurable v) (F.integrable v) (F.finite w b j v)).2
  rw [← F.formula] at h
  change (scale E Ψ).n w b j 0 (action w P v) ≤ Real.sqrt K * (scale E Ψ).n w b j 0 v
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ((scale E Ψ).nn ..))
  have he : (fun y => reflectProfile (physical (action w P v) y)) =
      fun y q => ((0:ℂ) + reflected a y q) • reflectProfile (physical v y) q := by
    funext y q
    rw [hP.reflect,zero_add,smul_eq_mul]
    rfl
  rw [mul_pow,Real.sq_sqrt hK,F.formula,he]
  exact h

end
end OnePatch.Angular.Calculus.Realization
