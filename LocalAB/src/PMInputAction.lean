import PMPreserve
import RTemperate

/-! Base coefficients and time-dependent slope cutoffs act on the spectral
test space, even though they have no decay in the omitted variable. -/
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

theorem temp_pullback {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y → ℝ}
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (L : X →L[ℝ] Y) :
    HasTemperateGrowth (f ∘ L) := by
  refine ⟨hs.comp L.contDiff,fun n => ?_⟩
  have hi := (hc.iteratedFDeriv n).isCompact_range (hs.continuous_iteratedFDeriv
    (m := n) (mod_cast le_top))
  obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨0,C * ‖L‖ ^ n,fun x => ?_⟩
  rw [L.iteratedFDeriv_comp_right hs x (mod_cast le_top),pow_zero,mul_one]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC _ (Set.mem_range_self (L x))) (by positivity)

theorem exists_base_action (a : ℝ → ℝ × E → ℝ)
    (hs : ContDiff ℝ ∞ (uncurry a)) (hc : HasCompactSupport (uncurry a))
    (h : ∀ ε, ∃ r : ℝ, r < 1/4 ∧ ∀ y : ℝ × E, r < |y.1| → a ε y = 0) :
    ∃ A : Family E Ψ, ∀ w, ScalarAction w A (fun y _ => w.radius * a w.radius y) := by
  apply scalar_family (a := fun w y _ => w.radius * a w.radius y)
  intro w
  obtain ⟨r,hr,h⟩ := h w.radius
  have hd : ContDiff ℝ ∞ (a w.radius) := hs.comp (contDiff_const.prodMk contDiff_id)
  have hk : HasCompactSupport (a w.radius) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
    intro z hz
    exact ⟨(w.radius,z),subset_closure (show (w.radius,z) ∈ support (uncurry a) from hz),rfl⟩
  let L : Phase E →L[ℝ] ℝ × E := timeProj.prod xiProj
  refine preserves_collar (temp_mul (HasTemperateGrowth.const w.radius)
    (temp_pullback hd hk L)) hr ?_
  intro t ht
  exact ⟨0,fun x _ => by rw [h (t,x) ht,mul_zero]⟩

theorem exists_cut_action (χ : ℝ × E → ℝ) (hs : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (h : ∃ r : ℝ, r < 1/4 ∧ ∀ t : ℝ, r < |t| → ∀ q, χ (t,q) = 0) :
    ∃ X : Family E Ψ, ∀ w, ScalarAction w X (fun y q => χ (y.1,q)) := by
  apply scalar_family (a := fun _ y q => χ (y.1,q))
  intro _
  obtain ⟨r,hr,h⟩ := h
  let L : Phase E →L[ℝ] ℝ × E := timeProj.prod etaProj
  exact preserves_collar (temp_pullback hs hc L) hr (fun t ht => ⟨0,fun _ q => h t ht q⟩)

end
end OnePatch.Angular.Calculus.Realization
