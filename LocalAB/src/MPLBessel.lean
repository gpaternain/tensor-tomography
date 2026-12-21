import MPLTrace
import MPLScale
import MPLSchur

/-! Local L² estimates for unnormalised synthesis, uniform in the real radius
and dimension of the target Hilbert space. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000


theorem band_bessel (p : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : (Fin p → ℝ) → H, Integrable f →
      Integrable (fun η => ‖f η‖^2) → ∀ r : ℝ,
        (∫ x in Metric.ball 0 r, ‖bandIntegral f (realAngles x)‖^2) ≤ K * ∫ η, ‖f η‖^2 := by
  have hn : 0 ≤ ∫ x : Fin p → ℝ, gaussKernel x := integral_nonneg gaussKernel_nn
  refine ⟨Real.exp p * (∫ x : Fin p → ℝ, gaussKernel x),by positivity,?_⟩
  intro f hf hsq r
  let t := max r 1
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hw : Integrable (ballWeight (p := p) t) :=
    (gaussWeight_int (p := p) zero_lt_one).comp_smul (inv_ne_zero ht.ne')
  have hp (x : Fin p → ℝ) : 0 ≤ ballWeight t x := (Real.exp_pos _).le
  have hk : Integrable (ballKernel (p := p) t) :=
    (gaussKernel_int.comp_smul ht.ne').const_mul _
  have hk' (x : Fin p → ℝ) : 0 ≤ ballKernel t x :=
    mul_nonneg (pow_nonneg ht.le _) (gaussKernel_nn _)
  obtain ⟨hi,he⟩ := weighted_trace hf hw hp
  have hs : (∫ x, ballWeight t x * ‖bandIntegral f (realAngles x)‖^2) ≤
      (∫ x : Fin p → ℝ, gaussKernel x) * ∫ η, ‖f η‖^2 := by
    rw [he, ← ballKernel_mass ht]
    refine band_schur hk (ballKernel_cont t) hk' (ballKernel_even t) hsq ?_
    intro y
    rw [norm_mul,ballWeight_transform ht]
  let g := fun x => Real.exp p * (ballWeight t x * ‖bandIntegral f (realAngles x)‖^2)
  have hg : Integrable g := hi.const_mul _
  have hgp (x : Fin p → ℝ) : 0 ≤ g x :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hp _) (sq_nonneg _))
  calc
    _ ≤ ∫ x in Metric.ball 0 r, g x := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hg.integrableOn ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx' : ‖x‖ ≤ t :=
        (mem_ball_zero_iff.mp hx).le.trans (le_max_left _ _)
      unfold g
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (ballWeight_lower ht hx')
    _ ≤ ∫ x, g x := setIntegral_le_integral hg (Eventually.of_forall hgp)
    _ ≤ _ := by
      unfold g
      rw [integral_const_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le

end
end OnePatch.Midpoint
