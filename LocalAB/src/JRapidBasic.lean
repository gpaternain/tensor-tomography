import PMInputTest
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! A uniform bound for the Fourier transforms of all slices of a
compactly supported continuous family. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6700

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ Y]
    [NormedSpace ℂ F] in
theorem slice_compact {f : X × Y → F} (hc : HasCompactSupport f) (y : Y) :
    HasCompactSupport (fun x => f (x,y)) := by
  apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_fst)
  intro x hx
  exact ⟨(x,y), subset_tsupport f hx, rfl⟩

omit [NormedSpace ℝ Y] in
theorem slice_fourier_bound (f : X × Y → F) (hs : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ξ, ‖𝓕 (fun x => f (x,y)) ξ‖ ≤ C := by
  obtain ⟨M,hM⟩ := (hc.isCompact_range hs).exists_bound_of_continuousOn continuous_id.continuousOn
  let K := Prod.fst '' tsupport f
  have hk : IsCompact K := hc.image continuous_fst
  let g := K.indicator (fun _ : X => M)
  have hg : Integrable g := (integrableOn_const.mpr (Or.inr hk.measure_lt_top)).integrable_indicator
    hk.measurableSet
  refine ⟨max 1 (∫ x, g x),lt_max_of_lt_left one_pos,?_⟩
  intro y ξ
  have h := VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ X)
    (fun x => f (x,y)) ξ
  refine h.trans ((integral_mono
    ((hs.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (slice_compact hc y)).norm hg ?_).trans (le_max_right _ _))
  intro x
  by_cases hx : x ∈ K
  · rw [show g x = M from Set.indicator_of_mem hx _]
    exact hM _ (Set.mem_range_self _)
  · have hz : f (x,y) = 0 := by
      by_contra ht
      exact hx ⟨(x,y),subset_tsupport f ht,rfl⟩
    rw [show g x = 0 from Set.indicator_of_not_mem hx _]
    change ‖f (x,y)‖ ≤ 0
    rw [hz,norm_zero]

theorem slice_inversion (f : X × Y → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (y : Y) : 𝓕⁻ (𝓕 (fun x => f (x,y))) = (fun x => f (x,y)) := by
  obtain ⟨G,hG⟩ := OnePatch.Angular.Calculus.Realization.compact_schwartz (fun x => f (x,y))
    (hs.comp (contDiff_id.prodMk contDiff_const)) (slice_compact hc y)
  rw [← show (⇑G : X → ℂ) = (fun x => f (x,y)) from funext hG]
  exact G.continuous.fourier_inversion G.integrable
    (SchwartzMap.fourierTransformCLM ℂ G).integrable

end
end OnePatch.Midpoint
