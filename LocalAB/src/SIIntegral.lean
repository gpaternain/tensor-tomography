import SIPath
import SIImplicit
namespace OnePatch.Physical.Geometry.Contour.IVP
open Set Filter Metric Topology Function MeasureTheory
open scoped ContDiff NNReal Nat
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

open intervalIntegral
open scoped Interval
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

abbrev Window := Icc (-2:ℝ) 2
def project : ℝ → Window := projIcc (-2:ℝ) 2 (by norm_num)

theorem project_continuous : Continuous project := continuous_projIcc

theorem project_of_mem {t : ℝ} (h : t ∈ Window) : project t = ⟨t,h⟩ :=
  projIcc_of_mem _ h

def constPath : Y →L[ℝ] C(Window,Y) :=
  LinearMap.mkContinuous
    ({ toFun := ContinuousMap.const Window
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Y →ₗ[ℝ] C(Window,Y))
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)

omit [CompleteSpace Y] [NormedSpace ℝ Y] in
theorem projected_continuous (c : C(Window,Y)) :
    Continuous (fun t => c (project t)) := c.continuous.comp project_continuous

theorem integral_derivative (c : C(Window,Y)) (t : ℝ) :
    HasDerivAt (fun r => ∫ x in (0:ℝ)..r, c (project x)) (c (project t)) t :=
  integral_hasDerivAt_right ((projected_continuous c).intervalIntegrable _ _)
    ((projected_continuous c).stronglyMeasurableAtFilter _ _) (projected_continuous c).continuousAt

/-- The Volterra integral on the fixed time interval. -/
def intPath : C(Window,Y) →L[ℝ] C(Window,Y) :=
  LinearMap.mkContinuous
    ({ toFun := fun c => ⟨fun t => ∫ x in (0:ℝ)..t.1, c (project x),
          (continuous_iff_continuousAt.mpr fun r => (integral_derivative c r).continuousAt).comp
            continuous_subtype_val⟩
       map_add' := fun c d => ContinuousMap.ext fun _ =>
         intervalIntegral.integral_add ((projected_continuous c).intervalIntegrable _ _)
           ((projected_continuous d).intervalIntegrable _ _)
       map_smul' := fun r c => ContinuousMap.ext fun _ => intervalIntegral.integral_smul r _ }
      : C(Window,Y) →ₗ[ℝ] C(Window,Y))
    2 (fun c => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      have h : |t.1 - 0| ≤ 2 := by rw [sub_zero]; exact abs_le.mpr t.2
      rw [mul_comm]
      exact (norm_integral_le_of_norm_le_const (a := 0) (b := t.1)
        (f := fun r => c (project r)) fun r _ => c.norm_coe_le_norm _).trans
          (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

theorem intPath_derivative (c : C(Window,Y)) (t : ℝ) (ht : t ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt (fun r => (intPath (Y := Y) c) (project r)) (c (project t)) t := by
  apply (integral_derivative c t).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  rw [project_of_mem (Ioo_subset_Icc_self hr)]
  rfl

theorem intPath_initial (c : C(Window,Y)) : intPath (Y := Y) c (project 0) = 0 := by
  rw [project_of_mem (show (0:ℝ) ∈ Window by norm_num [Window])]
  exact integral_same

end
end OnePatch.Physical.Geometry.Contour.IVP
