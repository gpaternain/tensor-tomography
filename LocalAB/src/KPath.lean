import SNormalize
import SCRegular

/-! The normalized derivative along one curve. Differentiation of the
longitudinal speed supplies the rank-dependent zeroth order term. -/
namespace OnePatch.Physical.Geometry.Contour.SprayPatch
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 155000

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem dir_normalize {y : Space Z × Space Z} (hn : y.2.2.1 ≠ 0) :
    y.2.2.1 • dir (normalize y).2 = y.2 := by
  have h : dir (normalize y).2 = y.2.2.1⁻¹ • y.2 := by
    ext <;> simp [dir,normalize,hn]
  rw [h,smul_inv_smul₀ hn]

/-- The normalized function has weight k. Its transport derivative has weight k+1. -/
theorem weighted_derivative {A : Acceleration Z} {x : ℝ → Space Z × Space Z} {t : ℝ}
    (hd : HasDerivAt x ((x t).2, A (x t).1 (x t).2 (x t).2) t)
    (hn : (x t).2.2.1 ≠ 0) (k : ℕ) {F : Space Z → ℝ × Z → ℂ}
    (hf : DifferentiableAt ℝ (uncurry F) (normalize (x t))) :
    HasDerivAt (fun r => ((x r).2.2.1 : ℂ)^k * uncurry F (normalize (x r)))
      (((x t).2.2.1 : ℂ)^(k+1) *
        (fderiv ℝ (uncurry F) (normalize (x t)) (field A (normalize (x t))) +
          ((k : ℂ) * (speed A (normalize (x t)) : ℂ)) * uncurry F (normalize (x t)))) t := by
  let a := (x t).2.2.1
  let b := speed A (normalize (x t))
  have he : (A (x t).1 (x t).2 (x t).2).2.1 = a^2 * b := by
    have h (v : Space Z) :
        A (x t).1 (a • v) (a • v) = a • a • A (x t).1 v v := by
      simp only [map_smul,ContinuousLinearMap.smul_apply]
    have hh := h (dir (normalize (x t)).2)
    rw [show a • dir (normalize (x t)).2 = _ from dir_normalize hn] at hh
    rw [hh,Prod.smul_snd,Prod.smul_fst,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_eq_mul,
      sq,mul_assoc]
    rfl
  have h₁ := (split_deriv (split_deriv (split_deriv hd).2).2).1
  rw [he] at h₁
  have h₂ : HasDerivAt (fun r => ((x r).2.2.1 : ℂ)^k)
      ((k : ℂ) * (a : ℂ)^(k+1) * (b : ℂ)) t := by
    have h₀ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h₁.pow k)
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_pow] at h₀
    have heq : (k:ℂ) * (a:ℂ)^(k-1) * ((a:ℂ)^2 * (b:ℂ)) =
        (k:ℂ) * (a:ℂ)^(k+1) * (b:ℂ) := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one,pow_succ]; ring
    rw [← heq]
    simpa only [a,Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_pow] using h₀
  have h₃ := hf.hasFDerivAt.comp_hasDerivAt t (normalize_derivative hd hn)
  rw [map_smul,Complex.real_smul] at h₃
  convert h₂.mul h₃ using 1
  simp only [a,b,Function.comp_apply,pow_succ]
  ring

end
end OnePatch.Physical.Geometry.Contour.SprayPatch

