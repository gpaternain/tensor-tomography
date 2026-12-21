import JRapidBasic

/-! Uniform decay to arbitrary polynomial order, by differentiating
only in the base variable. The induction works for Banach-valued functions. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Real
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6700

variable {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem uniform_fourier_decay (f : X × Y → F) (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ξ, (1 + ‖ξ‖)^k * ‖𝓕 (fun x => f (x,y)) ξ‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    simpa only [pow_zero,one_mul] using slice_fourier_bound f hs.continuous hc
  | succ k ih =>
    let L := ContinuousLinearMap.inl ℝ X Y
    let d := fun z => (fderiv ℝ f z).comp L
    have ds : ContDiff ℝ ∞ d :=
      (hs.fderiv_right (by simp)).clm_comp contDiff_const
    have dc : HasCompactSupport d :=
      (hc.fderiv ℝ).comp_left (g := fun T : (X × Y) →L[ℝ] F => T.comp L) rfl
    obtain ⟨A,hA,ha⟩ := ih f hs hc
    obtain ⟨B,hB,hb⟩ := ih d ds dc
    refine ⟨A+B/(2*π),by positivity,?_⟩
    intro y ξ
    let u := fun x => f (x,y)
    have du : ContDiff ℝ ∞ u := hs.comp (contDiff_id.prodMk contDiff_const)
    have eq : fderiv ℝ u = fun x => d (x,y) := by
      funext x
      exact (((hs.differentiable (by simp) (x,y)).hasFDerivAt).comp x
        (hasFDerivAt_prodMk_left x y)).fderiv
    have hI : Integrable u := du.continuous.integrable_of_hasCompactSupport (slice_compact hc y)
    have hI' : Integrable (fderiv ℝ u) := by
      rw [eq]
      exact (ds.continuous.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (slice_compact dc y)
    have he := hb y ξ
    rw [← eq,fourierIntegral_fderiv hI (du.differentiable (by simp)) hI',
      VectorFourier.norm_fourierSMulRight,ContinuousLinearMap.neg_apply,norm_neg,innerSL_apply_norm] at he
    change (1 + ‖ξ‖)^(k+1) * ‖𝓕 u ξ‖ ≤ A + B/(2*π)
    rw [pow_succ,mul_add,mul_one,add_mul]
    refine add_le_add (ha y ξ) ((le_div_iff₀ (by positivity : 0 < 2*π)).mpr ?_)
    convert he using 1
    ring
end
end OnePatch.Midpoint
