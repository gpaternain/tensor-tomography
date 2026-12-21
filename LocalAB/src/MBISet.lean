import MBIntegral
import MSBase

/-! Testing an L² integral against indicators of finite measure sets. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    {s : Set Y} {f : X → Lp ℂ 2 ν} {g : X → Y → ℂ}

theorem lp2_local (hν : ν s < ∞) (u : Lp ℂ 2 ν) : IntegrableOn u s ν := by
  haveI : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hν.ne
  exact ((Lp.memLp u).restrict s).integrable (by norm_num)

theorem lp2_local_bound (hs : MeasurableSet s) (hν : ν s < ∞) (u : Lp ℂ 2 ν) :
    ‖∫ y in s, ‖u y‖ ∂ν‖ ≤ ‖indicatorConstLp 2 hs hν.ne (1 : ℝ)‖ * ‖u‖ := by
  let w : Lp ℝ 2 ν := (Lp.memLp u).norm.toLp _
  have hw : w =ᵐ[ν] (fun y => ‖u y‖) := (Lp.memLp u).norm.coeFn_toLp
  have hn : ‖w‖ = ‖u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw, eLpNorm_norm, ← Lp.norm_def]
  rw [← integral_congr_ae (ae_restrict_of_ae hw),
    ← L2.inner_indicatorConstLp_one hs hν.ne, ← hn]
  exact norm_inner_le_norm _ _

theorem lp2_product_local (hf : Integrable f μ)
    (hg : Measurable (Function.uncurry g))
    (he : ∀ x, f x =ᵐ[ν] g x) (hs : MeasurableSet s) (hν : ν s < ∞)
    : Integrable (Function.uncurry g) (μ.prod (ν.restrict s)) := by
  haveI : IsFiniteMeasure (ν.restrict s) := isFiniteMeasure_restrict.mpr hν.ne
  have hm : AEStronglyMeasurable (Function.uncurry g) (μ.prod (ν.restrict s)) :=
    hg.aestronglyMeasurable
  refine (integrable_prod_iff hm).mpr ⟨Eventually.of_forall fun x => ?_, ?_⟩
  · exact (lp2_local hν (f x)).congr (ae_restrict_of_ae (he x))
  · apply (hf.norm.const_mul ‖indicatorConstLp 2 hs hν.ne (1 : ℝ)‖).mono'
      hm.norm.integral_prod_right'
    refine Eventually.of_forall fun x => ?_
    change ‖∫ y in s, ‖g x y‖ ∂ν‖ ≤ _
    have hh : (fun y => ‖f x y‖) =ᵐ[ν] (fun y => ‖g x y‖) := (he x).fun_comp norm
    rw [← integral_congr_ae (ae_restrict_of_ae hh)]
    exact lp2_local_bound hs hν (f x)

theorem lp2_setIntegral (hf : Integrable f μ)
    (he : ∀ x, f x =ᵐ[ν] g x) (hs : MeasurableSet s) (hν : ν s < ∞) :
    (∫ y in s, (∫ x, f x ∂μ) y ∂ν) = ∫ x, ∫ y in s, g x y ∂ν ∂μ := by
  rw [← L2.inner_indicatorConstLp_one hs hν.ne, ← integral_inner hf]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [L2.inner_indicatorConstLp_one]
  exact integral_congr_ae (ae_restrict_of_ae (he x))

end
end OnePatch.Midpoint
