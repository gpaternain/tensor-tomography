import AngularGerm

/-! Transfer of angular Fourier data under equality of real germs.
All real sine images and their real translates stay within a ball of radius t. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Set OnePatch.Physical.Geometry.Contour
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {p m : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {μ : Measure (Fin p → ℝ)} {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ}
    {w f : (Fin p → ℂ) → H}

theorem real_data_transfer (eq : ∀ᶠ x in 𝓝 0, f (realAngles x) = w (realAngles x))
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ w u t c) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData μ f u t c := by
  obtain ⟨a,ha,he⟩ := Metric.mem_nhds_iff.mp eq
  filter_upwards [Ioo_mem_nhdsGT ha, data] with t ht hd
  obtain ⟨c,hc⟩ := hd
  have h (x : Fin p → ℝ) :
      f (sineAngles t (realAngles x)) = w (sineAngles t (realAngles x)) := by
    let y : Fin p → ℝ := fun i => t * Real.sin (x i)
    have hy : ‖y‖ ≤ t := by
      apply (pi_norm_le_iff_of_nonneg ht.1.le).mpr
      intro i
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_right ht.1.le (Real.abs_sin_le_one _)
    have heq : sineAngles t (realAngles x) = realAngles y := by
      funext i
      simp only [sineAngles, realAngles, y, Complex.ofReal_mul, Complex.ofReal_sin]
    rw [heq]
    exact he (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hy.trans_lt ht.2))
  have hi (k : Frequencies p) :
      angularIntegrand (f ∘ sineAngles t) k = angularIntegrand (w ∘ sineAngles t) k := by
    funext x
    simp only [angularIntegrand, Function.comp_apply, h]
  have hco (k : Frequencies p) :
      angularCoefficient μ (f ∘ sineAngles t) k = angularCoefficient μ (w ∘ sineAngles t) k := by
    simp only [angularCoefficient, hi]
  refine ⟨c, ?_, ?_, hc.smoothBase, hc.inversion⟩
  · intro k r
    rw [hco, hi]
    exact hc.shifted k r
  · intro q
    rw [hco]
    exact hc.coefficient q

end
end OnePatch.Midpoint
