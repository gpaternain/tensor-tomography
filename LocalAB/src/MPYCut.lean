import MBIFrame

/-! Complex-linear localization on the base L² space. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {s : Set Y}

private def cutLp (hs : MeasurableSet s) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp u).indicator hs).toLp _

private theorem cutLp_ae (hs : MeasurableSet s) (u : Lp ℂ 2 μ) :
    cutLp hs u =ᵐ[μ] s.indicator u :=
  ((Lp.memLp u).indicator hs).coeFn_toLp

private theorem cutLp_le (hs : MeasurableSet s) (u : Lp ℂ 2 μ) :
    ‖cutLp hs u‖ ≤ ‖u‖ := by
  rw [cutLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_indicator_le _)

private def cutLinear (μ : Measure Y) (hs : MeasurableSet s) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := cutLp hs
  map_add' u v := by
    apply Lp.ext
    filter_upwards [cutLp_ae hs (u+v), Lp.coeFn_add u v, cutLp_ae hs u, cutLp_ae hs v,
      Lp.coeFn_add (cutLp hs u) (cutLp hs v)] with y hu h hu' hv' h'
    rw [hu,h',Pi.add_apply,hu',hv']
    by_cases hy : y ∈ s
    · simp only [indicator_of_mem hy, h, Pi.add_apply]
    · simp [hy]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [cutLp_ae hs (c • u), Lp.coeFn_smul c u,
      cutLp_ae hs u, Lp.coeFn_smul c (cutLp hs u)] with y hu h hu' h'
    rw [RingHom.id_apply,hu,h',Pi.smul_apply,hu']
    by_cases hy : y ∈ s
    · simp only [indicator_of_mem hy, h, Pi.smul_apply]
    · simp [hy]

/-- Restriction followed by extension by zero, as a contraction in L². -/
def baseCut (μ : Measure Y) (hs : MeasurableSet s) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (cutLinear μ hs).mkContinuous 1 (fun u => by rw [one_mul]; exact cutLp_le hs u)

theorem baseCut_ae (hs : MeasurableSet s) (u : Lp ℂ 2 μ) :
    baseCut μ hs u =ᵐ[μ] s.indicator u := cutLp_ae hs u

theorem baseCut_norm_le (μ : Measure Y) (hs : MeasurableSet s) :
    ‖baseCut μ hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => by
    rw [one_mul]; exact cutLp_le hs u)

theorem baseCut_norm_sq (hs : MeasurableSet s) {u : Lp ℂ 2 μ} {f : Y → ℂ}
    (hf : u =ᵐ[μ] f) : ‖baseCut μ hs u‖^2 = ∫ y in s, ‖f y‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [baseCut_ae hs u, hf] with y hy h
  rw [hy,real_inner_self_eq_norm_sq]
  by_cases hys : y ∈ s
  · simp only [indicator_of_mem hys,h]
  · simp [hys]

end
end OnePatch.Midpoint
