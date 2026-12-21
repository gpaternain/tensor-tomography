import MPYCut
import MPYPhysical

/-! A base cutoff after the physical transform, including the exact L² identity. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter OnePatch.Angular.Calculus.Realization
open OnePatch.Physical.Geometry.Contour OnePatch.Packets Module
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ} {s : Set (ℝ × E)}
  {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E))}

theorem observed_cut (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × E)))
    (hs : MeasurableSet s) (x : Fin p → ℝ) :
    observed (slopeFrame b) ((baseCut volume hs).comp L) v x =
      baseCut volume hs (observed (slopeFrame b) L v x) := by
  have hf := band_real_integrable (spectrum_int (L := L) (slopeFrame_cont b)
    (slopeFrame_lower b) v) x
  unfold observed trace bandIntegral
  rw [← (baseCut volume hs).integral_comp_comm hf]
  simp only [spectrum, ContinuousLinearMap.comp_apply, map_smul]

theorem observed_cut_physical_ae (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (hL : ∀ η, L (baseSlice v η) =ᵐ[volume]
      (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical v y η))
    (hs : MeasurableSet s) (x : Fin p → ℝ) :
    (fun y => observed (slopeFrame b) ((baseCut volume hs).comp L) v x y) =ᵐ[volume]
      s.indicator (fun y => physical v y (slopeFrame b x)) := by
  rw [observed_cut]
  refine (baseCut_ae hs _).trans ?_
  filter_upwards [observed_physical_ae v b hL x] with y h
  by_cases hy : y ∈ s
  · simpa only [Set.indicator_of_mem hy] using h
  · simp [hy]

theorem observed_cut_physical_norm_sq (v : Test E) (b : OrthonormalBasis (Fin p) ℝ E)
    (hL : ∀ η, L (baseSlice v η) =ᵐ[volume]
      (fun y => (jac (finrank ℝ E) : ℂ)⁻¹ * basePhysical v y η))
    (hs : MeasurableSet s) (x : Fin p → ℝ) :
    ‖observed (slopeFrame b) ((baseCut volume hs).comp L) v x‖^2 =
      ∫ y in s, ‖physical v y (slopeFrame b x)‖^2 := by
  rw [observed_cut]
  exact baseCut_norm_sq hs (observed_physical_ae v b hL x)

end
end OnePatch.Midpoint
