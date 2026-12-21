import MPXSlices

/-! Parseval for synthesis in only the spatial component of the base. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Packets OnePatch.Angular.Calculus.Realization
open scoped InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


abbrev BaseHilbert (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] :=
  Lp ℂ 2 (volume : Measure (ℝ × E))

variable {F : ℝ × E → ℂ} {v w : BaseHilbert E}

theorem base_sq_int (h : v =ᵐ[volume] F) : Integrable (fun y => ‖F y‖^2) := by
  have hm := (Lp.memLp v).ae_eq h
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem base_norm_sq (h : v =ᵐ[volume] F) : ‖v‖^2 = ∫ y, ‖F y‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy,real_inner_self_eq_norm_sq]

theorem SliceData.output (hF : SliceData F) (h : v =ᵐ[volume] F) :
    MemLp (partialSynth F) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm hF.meas.aestronglyMeasurable).mpr
  have hi := base_sq_int h
  rw [Measure.volume_eq_prod] at hi ⊢
  have hm : StronglyMeasurable (fun y => ‖partialSynth F y‖^2) := by
    simp only [pow_two]
    exact hF.meas.norm.mul hF.meas.norm
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall hF.integrable_sq,?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _),hF.parseval]
  exact hi.integral_prod_left.const_mul _

theorem SliceData.output_bound (hF : SliceData F) (h : v =ᵐ[volume] F)
    (hw : w =ᵐ[volume] partialSynth F) :
    ‖w‖ ≤ Real.sqrt (jac (Module.finrank ℝ E)) * ‖v‖ := by
  have hi := base_sq_int h
  have ho := base_sq_int hw
  rw [Measure.volume_eq_prod] at hi ho
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (jac_pos _).le,base_norm_sq h,base_norm_sq hw,
    Measure.volume_eq_prod,integral_prod _ hi,integral_prod _ ho,← integral_const_mul]
  exact (integral_congr_ae (Eventually.of_forall hF.parseval)).le

end
end OnePatch.Midpoint
