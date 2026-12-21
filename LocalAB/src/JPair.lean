import PMFourFull
import MLLine

/-! Passing from the base product with maximum norm to its Hilbert sum.
The induced map on L² is complex linear and preserves physical germs. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real Metric
open OnePatch.Physical.Geometry.Contour
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {p : ℕ}

local instance : MeasurableSpace (WithLp 2 (ℝ × X)) := borel _
local instance : BorelSpace (WithLp 2 (ℝ × X)) := ⟨rfl⟩

theorem pair_measure :
    MeasurePreserving (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X) volume volume := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X
  apply MeasurePreserving.symm e.symm.toHomeomorph.toMeasurableEquiv
  let b := stdOrthonormalBasis ℝ ℝ
  let c := stdOrthonormalBasis ℝ X
  refine ⟨e.symm.continuous.measurable,?_⟩
  change Measure.map e.symm volume = volume
  rw [Measure.volume_eq_prod,← b.addHaar_eq_volume,← c.addHaar_eq_volume,
    ← Basis.prod_addHaar,Basis.map_addHaar]
  have h := (b.prod c).addHaar_eq_volume
  rw [OrthonormalBasis.prod,Basis.toBasis_toOrthonormalBasis] at h
  exact h

theorem pair_lift {V : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure (ℝ × X))} {r R : ℝ}
    {u : (ℝ × X) × (Fin p → ℝ) → ℂ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ V (ball 0 R))
    (hv : ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂volume, y ∈ ball 0 r → V (realAngles x) y = u (y,x)) :
    ∃ W : (Fin p → ℂ) → Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × X))),
      DifferentiableOn ℂ W (ball 0 R) ∧ ∃ s : ℝ, 0 < s ∧
        ∀ᶠ x : Fin p → ℝ in 𝓝 0, ∀ᵐ y ∂volume, y ∈ ball 0 s →
          W (realAngles x) y = u ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X) y,x) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X
  have hm : MeasurePreserving e volume volume := pair_measure
  let A : Lp ℂ 2 (volume : Measure (ℝ × X)) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (ℝ × X))) := Lp.compMeasurePreservingₗᵢ ℂ e hm
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  have hn : e ⁻¹' ball 0 r ∈ 𝓝 (0 : WithLp 2 (ℝ × X)) := ht (ball_mem_nhds _ hr)
  obtain ⟨s,hs,hse⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨A ∘ V,A.toContinuousLinearMap.differentiable.comp_differentiableOn hd,s,hs,?_⟩
  filter_upwards [hv] with x hx
  filter_upwards [Lp.coeFn_compMeasurePreserving (V (realAngles x)) hm,
    hm.quasiMeasurePreserving.ae hx] with y hy hz
  intro h
  exact hy.trans (hz (hse (a := y) h))

end
end OnePatch.Midpoint
