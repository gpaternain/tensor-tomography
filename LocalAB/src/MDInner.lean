import MDPhysical

/-! Polarization of the exact physical norm. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*}


private theorem inner_two {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (x y : D) : 2 * ⟪x,y⟫ = ‖x+y‖^2 - ‖x‖^2 - ‖y‖^2 := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

theorem physical_inner (u v : Test E) :
    2 * ⟪u,v⟫ = jac (finrank ℝ E) *
      ∫ z : (ℝ × E) × E, 2 * ⟪physical u z.1 z.2,physical v z.1 z.2⟫
        ∂(volume.prod volume) := by
  have hi : Integrable (fun z : (ℝ × E) × E => ‖physical (u+v) z.1 z.2‖^2 - ‖physical u z.1 z.2‖^2)
      (volume.prod volume) := (physical_sq_int (u+v)).sub (physical_sq_int u)
  rw [inner_two,(physical_match (u+v)).exact_norm,(physical_match u).exact_norm,
    (physical_match v).exact_norm,← mul_sub,← mul_sub,
    ← integral_sub (physical_sq_int (u+v)) (physical_sq_int u),
    ← integral_sub hi (physical_sq_int v)]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [inner_two,physical_add,Pi.add_apply]

theorem physical_symmetric {T : Family E Ψ}
    (h : ∀ w : Setting Ψ, ∃ c : ℝ × E → E → ℝ,
      ∀ v : Test E, ∀ y q, physical (action w T v) y q = (c y q : ℂ) * physical v y q) :
    star T = T := by
  apply action_ext
  intro w v
  obtain ⟨c,hc⟩ := h w
  apply ext_inner_right ℝ
  intro u
  rw [action_adj]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [physical_inner,physical_inner]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [hc v,hc u,← Complex.real_smul,← Complex.real_smul,
    real_inner_smul_left,real_inner_smul_right]

end
end OnePatch.Angular.Calculus.Realization
