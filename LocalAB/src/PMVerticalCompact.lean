import PMVerticalShift

/-! Smooth compactly supported scalars provide all reflected derivative bounds. -/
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


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem uniform_slope_jets {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → E → ℂ} (hs : ContDiff ℝ ∞ (uncurry f))
    (hc : HasCompactSupport (uncurry f)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ∀ n ≤ m, ∀ q, ‖iteratedFDeriv ℝ n (f y) q‖ ≤ B := by
  let L := ContinuousLinearMap.inr ℝ D E
  have h (n : ℕ) : ∃ C : ℝ, ∀ y q, ‖iteratedFDeriv ℝ n (f y) q‖ ≤ C := by
    have hn := WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top)
    obtain ⟨K,hK⟩ := (hc.iteratedFDeriv n).exists_bound_of_continuous
      (hs.continuous_iteratedFDeriv hn)
    refine ⟨K * ‖L‖^n,fun y q => ?_⟩
    let g := fun z => uncurry f ((y,(0:E)) + z)
    have hg : ContDiff ℝ ∞ g := hs.comp (contDiff_const.add contDiff_id)
    have he : f y = g ∘ L := by ext x; simp [g,L]
    rw [he,ContinuousLinearMap.iteratedFDeriv_comp_right L (f := g) hg q (i := n) hn]
    have hh : ‖iteratedFDeriv ℝ n g (L q)‖ ≤ K := by
      unfold g
      rw [iteratedFDeriv_comp_add_left]
      exact hK _
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simpa using (mul_le_mul_of_nonneg_right hh (pow_nonneg (norm_nonneg L) n))
  choose C hC using h
  let F := (Finset.range (m+1)).image C
  have hm : F.Nonempty := by unfold F; simp
  refine ⟨max 0 (F.max' hm), le_max_left _ _, fun y i hi q => ?_⟩
  have hi' : C i ∈ F := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  exact (hC i y q).trans ((Finset.le_max' _ _ hi').trans (le_max_right _ _))

theorem ScalarAction.vertical_compact {Q : Family E Ψ} {a : ℝ × E → E → ℝ}
    (hQ : ∀ w, ScalarAction w Q a)
    (hs : ContDiff ℝ ∞ (uncurry (reflected a)))
    (hc : HasCompactSupport (uncurry (reflected a))) :
    Vertical (scale E Ψ) 0 0 Q := by
  let S := Prod.snd '' tsupport (uncurry (reflected a))
  have hS : IsCompact S := hc.image continuous_snd
  refine ScalarAction.vertical (f := fun _ => a)
    (c := fun _ _ => 0) (a := fun _ => reflected a) hQ ?_ ?_ hS ?_
  · intro w y q
    simp [reflected]
  · intro w
    simp only [zero_add]
    exact hs.continuous.stronglyMeasurable
  · intro m
    obtain ⟨B,hB,hjet⟩ := uniform_slope_jets hs hc m
    refine ⟨B,Eventually.of_forall fun w => Eventually.of_forall fun y => ?_⟩
    rw [norm_zero,pow_zero,mul_one]
    have hd : ContDiff ℝ ∞ (reflected a y) :=
      hs.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hB,hd,closure_minimal ?_ hS.isClosed,fun n hn q _ => hjet y n hn q⟩
    intro q hq
    exact ⟨(y,q),subset_closure (show (y,q) ∈ support (uncurry (reflected a)) from hq),rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem reflected_of_compact {a : ℝ × E → E → ℝ}
    (hs : ContDiff ℝ ∞ (uncurry a)) (hc : HasCompactSupport (uncurry a)) :
    ContDiff ℝ ∞ (uncurry (reflected a)) ∧ HasCompactSupport (uncurry (reflected a)) := by
  let e : E ≃ₜ E := (Homeomorph.neg E).trans (Homeomorph.smulOfNeZero (2*π) (by positivity))
  let L := (Homeomorph.refl (ℝ × E)).prodCongr e
  have hL : ContDiff ℝ ∞ (⇑L) := contDiff_fst.prodMk (contDiff_snd.neg.const_smul (2*π))
  exact ⟨Complex.ofRealCLM.contDiff.comp (hs.comp hL),
    (hc.comp_homeomorph L).comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

theorem ScalarAction.vertical_of_compact {Q : Family E Ψ} {a : ℝ × E → E → ℝ}
    (hQ : ∀ w, ScalarAction w Q a)
    (hs : ContDiff ℝ ∞ (uncurry a)) (hc : HasCompactSupport (uncurry a)) :
    Vertical (scale E Ψ) 0 0 Q :=
  ScalarAction.vertical_compact hQ (reflected_of_compact hs hc).1 (reflected_of_compact hs hc).2

omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem ReflectedBounds.of_compact {a : ∀ ε, Ψ ε → ℝ × E → E → ℝ} {S : Set E}
    (hS : IsCompact S)
    (hs : ∀ ε ψ, ContDiff ℝ ∞ (uncurry (a ε ψ)))
    (hc : ∀ ε ψ, HasCompactSupport (uncurry (a ε ψ)))
    (ht : ∀ ε ψ y, tsupport (reflected (a ε ψ) y) ⊆ S) :
    ReflectedBounds (fun w : Setting Ψ => a w.radius w.weight) S := by
  refine ⟨hS,fun w => (reflected_of_compact (hs w.radius w.weight)
    (hc w.radius w.weight)).1.continuous.stronglyMeasurable,fun m => ?_⟩
  have h (ε : ℝ) (ψ : Ψ ε) := reflected_of_compact (hs ε ψ) (hc ε ψ)
  choose K hK using fun ε ψ => uniform_slope_jets (h ε ψ).1 (h ε ψ).2 m
  refine ⟨K,Eventually.of_forall fun w => Eventually.of_forall fun y => ?_⟩
  exact ⟨(h w.radius w.weight).1.comp (contDiff_const.prodMk contDiff_id),
    ht _ _ _,fun n hn q _ => (hK _ _).2 y n hn q⟩

end
end OnePatch.Angular.Calculus.Realization
