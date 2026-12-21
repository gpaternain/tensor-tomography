import MPHMixed
import MPHMeas

/-! The canonical physical representative of every spectral test. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]


theorem matches_physical (v : Test E) : Matches (physical v) v := by
  have he (t : ℝ) (η : E) : slopeData (physical v) t η = fun x =>
      (√(jac (finrank ℝ E)) : ℂ)⁻¹ * synthesis (fun ξ => rep v (t,ξ,η)) x := by
    funext x
    rw [slopeData,physical_analysis]
    rfl
  constructor
  · intro t η
    rw [he]
    exact continuous_const.mul (synthesis_cont (rep_slice_int v t η))
  · intro t η
    obtain ⟨G,hG⟩ := base_schwartz v t η
    rw [he]
    simp_rw [hG]
    exact (synthesis_integrable G).const_mul _
  · intro t η ξ
    obtain ⟨G,hG⟩ := base_schwartz v t η
    rw [he]
    simp_rw [hG]
    rw [analysis_const,analysis_inversion G.continuous G.integrable (synthesis_integrable G),
      ← jac_sqrt,mul_assoc,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (jac_pos _)).ne')]

theorem spectral_sq_int (v : Test E) :
    Integrable (fun z : (ℝ × E) × E => ‖analysis (physical v z.1) z.2‖^2)
      (volume.prod volume) := by
  have h := matches_physical v
  refine (transfer_density ?_ (fun _ => sq_nonneg _) (norm_integrable v) (h.sq_slope)
    (fun t η => h.base_slice t η (rep_slice_int v t η))).1
  simp_rw [physical_analysis]
  exact (basePhysical_measurable v).norm.pow _

theorem physical_cont (v : Test E) (y : ℝ × E) : Continuous (physical v y) :=
  continuous_const.mul (synthesis_cont (basePhysical_int v y))

theorem physical_bounded (v : Test E) (y : ℝ × E) : ∃ D, ∀ q, ‖physical v y q‖ ≤ D := by
  refine ⟨‖(jac (finrank ℝ E) : ℂ)⁻¹‖ * (∫ η, ‖basePhysical v y η‖),?_⟩
  intro q
  rw [physical,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le (basePhysical_int v y).norm
  filter_upwards with η
  rw [norm_mul,phase_norm,one_mul]

theorem physical_slope_sq (v : Test E) (y : ℝ × E) :
    Integrable (fun q => ‖physical v y q‖^2) := by
  obtain ⟨D,hD⟩ := physical_bounded v y
  apply ((physical_int v y).norm.const_mul D).mono'
    ((physical_cont v y).norm.pow 2).aestronglyMeasurable
  filter_upwards with q
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_mul_of_nonneg_right (hD q) (norm_nonneg _)

theorem physical_sq_int (v : Test E) :
    Integrable (fun z : (ℝ × E) × E => ‖physical v z.1 z.2‖^2)
      (volume.prod volume) := by
  apply (integrable_prod_iff ((physical_measurable v).norm.pow 2).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (physical_slope_sq v),?_⟩
  apply ((spectral_sq_int v).integral_prod_left.const_mul (jac (finrank ℝ E))⁻¹).congr
  filter_upwards with y
  simp only [uncurry,Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _)]
  rw [analysis_sq (physical_cont v y) (physical_int v y)
    (by rw [physical_analysis]; exact basePhysical_int v y),
    inv_mul_cancel_left₀ (jac_pos _).ne']

theorem physical_match (v : Test E) : PhysicalMatch (physical v) v :=
  ⟨matches_physical v,physical_cont v,physical_int v,
    fun y => by rw [physical_analysis]; exact basePhysical_int v y,
    physical_bounded v,physical_sq_int v,spectral_sq_int v⟩

end
end OnePatch.Angular.Calculus.Realization
