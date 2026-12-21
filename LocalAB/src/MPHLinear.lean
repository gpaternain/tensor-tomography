import MPHMatch

/-! The normalized physical representative is linear and faithful. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]


omit [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
private theorem synth_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (x : E) :
    synthesis (fun ξ => f ξ + g ξ) x = synthesis f x + synthesis g x := by
  have hi {u : E → ℂ} (hu : Integrable u) :
      Integrable (fun ξ => phase (-ξ) x * u ξ) := by
    have hc : Continuous (fun ξ => phase (-ξ) x) := by unfold phase; fun_prop
    apply hu.mono (hc.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    filter_upwards with ξ
    rw [Pi.mul_apply,norm_mul,phase_norm,one_mul]
  simp only [synthesis,mul_add]
  exact integral_add (hi hf) (hi hg)

theorem physical_add (u v : Test E) : physical (u+v) = physical u + physical v := by
  have h (y : ℝ × E) : basePhysical (u+v) y = fun η =>
      basePhysical u y η + basePhysical v y η := by
    funext η
    simp only [basePhysical,map_add,SchwartzMap.add_apply,
      synth_add (rep_slice_int u y.1 η) (rep_slice_int v y.1 η),mul_add]
  funext y q
  simp only [physical,h,Pi.add_apply,synth_add (basePhysical_int u y) (basePhysical_int v y),
    mul_add]

theorem physical_smul (r : ℝ) (u : Test E) : physical (r • u) = r • physical u := by
  have h (y : ℝ × E) : basePhysical (r • u) y = fun η => (r:ℂ) * basePhysical u y η := by
    funext η
    simp only [basePhysical,map_smul,SchwartzMap.smul_apply,Complex.real_smul,synthesis_const]
    exact mul_left_comm _ _ _
  funext y q
  simp only [physical,h,Pi.smul_apply,Complex.real_smul,synthesis_const]
  exact mul_left_comm _ _ _

variable (E) in
def physicalLinear : Test E →ₗ[ℝ] (ℝ × E → E → ℂ) :=
  ⟨⟨physical,physical_add⟩,physical_smul⟩

theorem physical_sub (u v : Test E) : physical (u-v) = physical u - physical v :=
  map_sub (physicalLinear E) u v

theorem physical_injective : Injective (physical (E := E)) := by
  intro u v h
  apply test_ext
  rintro ⟨t,ξ,η⟩
  have hu := (matches_physical u).eq t η ξ
  rw [h,(matches_physical v).eq] at hu
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jac_pos _)).ne') hu.symm

end
end OnePatch.Angular.Calculus.Realization
