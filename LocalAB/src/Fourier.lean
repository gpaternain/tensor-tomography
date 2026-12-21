import Gaussian
import Locality

namespace OnePatch.Gaussian
open Filter Set Topology Real MeasureTheory
noncomputable section
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T ε : ℝ} {μ : Measure ℝ}

def Data.shift (d : Data W μ T) (ξ : ℝ) : Data W μ T where
  z := d.z
  point := d.point
  bound := d.bound
  a θ := Complex.exp (-Complex.I * d.z θ * ξ) • d.a θ
  amplitude := by
    have ha := d.amplitude
    have hz := d.point
    fun_prop
  integrable := by
    have ha := d.amplitude
    have hz := d.point
    apply (d.integrable.norm.const_mul (exp (T*|ξ|))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop))
    refine Eventually.of_forall fun θ => ?_
    rw [norm_smul,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (d.bound θ) (abs_nonneg ξ)

theorem Data.shift_K (d : Data W μ T) (ξ η : ℝ) :
    (d.shift ξ).K η = d.K (η+ξ) := by
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only [shift]
  rw [smul_smul,← Complex.exp_add,Complex.ofReal_add,mul_add]

private def atten (z : ℂ) (r : ℝ) := Complex.exp (-(z^2) / (4 * r))

private theorem atten_limit (z : ℂ) : Tendsto (atten z) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => (r : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ht := (h.const_mul (-(z^2) / 4)).cexp
  rw [mul_zero,Complex.exp_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  change Complex.exp (_ * _) = _
  rw [← div_eq_mul_inv, div_div]
  rfl

private theorem limit_atten (d : Data W μ T) :
    Tendsto (fun r => ∫ θ, atten (d.z θ) r • d.a θ ∂μ) atTop (𝓝 (∫ θ, d.a θ ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun θ => exp (T^2) * ‖d.a θ‖) _ _ (d.integrable.norm.const_mul _)
  · refine Eventually.of_forall fun θ => ?_
    have ht := (atten_limit (d.z θ)).smul
      (tendsto_const_nhds (x := d.a θ) (f := (atTop : Filter ℝ)))
    rw [one_smul] at ht
    exact ht
  · refine Eventually.of_forall fun r => Continuous.aestronglyMeasurable ?_
    have ha := d.amplitude
    have hz := d.point
    unfold atten
    fun_prop
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    refine Eventually.of_forall fun θ => ?_
    dsimp only
    rw [norm_smul,atten,Complex.norm_exp]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_div,norm_neg,norm_pow,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (zero_le_one.trans hr),show ‖(4 : ℂ)‖ = 4 by norm_num]
    exact (div_le_self (sq_nonneg _) (by linarith)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (d.bound θ) 2)

variable [CompleteSpace W] [SFinite μ]

private theorem at_zero (d : Data W μ T) (h : ∀ r > 0, inverse d.K r 0 = 0) :
    d.K 0 = 0 := by
  have hzero (r : ℝ) (hr : 0 < r) : (∫ θ, atten (d.z θ) r • d.a θ ∂μ) = 0 := by
    have hi := h r hr
    rw [inverse_swap d hr] at hi
    have he : (√(π/r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    apply (smul_eq_zero.mp (show (√(π/r) : ℂ) •
      (∫ θ, atten (d.z θ) r • d.a θ ∂μ) = 0 from ?_)).resolve_left he
    rw [← hi,← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun θ => ?_
    dsimp only
    rw [gaussian_phase hr,smul_smul,Complex.ofReal_zero,zero_sub,neg_sq,mul_comm]
    rfl
  have ht := tendsto_nhds_unique (limit_atten d) (tendsto_const_nhds (x := (0 : W)) |>.congr'
    (show (fun _ : ℝ => (0 : W)) =ᶠ[atTop]
      (fun r => ∫ θ, atten (d.z θ) r • d.a θ ∂μ) from
      (eventually_gt_atTop 0).mono fun r hr => (hzero r hr).symm))
  simpa [Data.K] using ht

theorem uniqueness (d : Data W μ T)
    (h : ∀ ξ : ℝ, ∀ r > 0, (∫ η, damp r (η-ξ) • d.K η) = 0) (ξ : ℝ) :
    d.K ξ = 0 := by
  rw [← zero_add ξ,← Data.shift_K]
  apply at_zero
  intro r hr
  rw [← h ξ r hr,← integral_add_right_eq_self (fun η => damp r (η-ξ) • d.K η) ξ]
  apply integral_congr_ae
  refine Eventually.of_forall fun η => ?_
  dsimp only
  rw [Data.shift_K,add_sub_cancel_right]
  simp [wave,damp,Complex.ofReal_exp]

def packet (ξ r : ℝ) := wave (1/(4*r)) (-Complex.I * ξ)

theorem packet_test (ξ η : ℝ) {r : ℝ} (hr : 0 < r) :
    test (packet ξ r) η = (√(π/(1/(4*r))) : ℂ) * damp r (η-ξ) := by
  have he : test (packet ξ r) η = ∫ t,
      wave (1/(4*r)) (Complex.I * ((η-ξ : ℝ) : ℂ)) t := by
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only [phase, packet, wave]
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [he,gaussian_phase (by positivity),mul_comm,damp,Complex.ofReal_exp]
  congr 2
  push_cast
  have hne := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp
  ring

/-- For contour transforms it suffices to test with all modulated Gaussians. -/
theorem packet_uniqueness (d : Data W μ T)
    (h : ∀ ξ : ℝ, ∀ r > 0, (∫ η, test (packet ξ r) η • d.K η) = 0) (ξ : ℝ) :
    d.K ξ = 0 := by
  apply uniqueness d _ ξ
  intro ν r hr
  have he := h ν r hr
  simp_rw [packet_test ν _ hr,mul_smul] at he
  rw [integral_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (by positivity))

open scoped ContDiff
open OnePatch.Transport

/-- One compact cutoff suffices. Subtracting the compact part of the test
leaves an exterior test, so no density theorem for Schwartz space is needed. -/
theorem compact_uniqueness (d : Data W μ T) (hT : 0 < T)
    (χ : ℝ → ℂ) (hc : Test univ χ) (hχ : ∀ t, |t| < 2*T → χ t = 1)
    (h : ∀ ψ, Test univ ψ → Integrable (fun η => test ψ η • d.K η) ∧
      (∫ η, test ψ η • d.K η) = 0) (ξ : ℝ) : d.K ξ = 0 := by
  apply packet_uniqueness d _ ξ
  intro ν r hr
  let p := packet ν r
  have hp : ContDiff ℝ ∞ p := by
    have hx : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    unfold p packet wave
    exact ((contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)).cexp
  have hi : Integrable p := by
    apply (integrable_exp_neg_mul_sq (show 0 < 1/(4*r) by positivity)).mono'
      hp.continuous.aestronglyMeasurable
    refine Eventually.of_forall fun t => ?_
    unfold p packet wave
    rw [Complex.norm_exp,Complex.add_re,← Complex.ofReal_pow,← Complex.ofReal_neg,
      Complex.re_ofReal_mul,Complex.ofReal_re]
    simp [Complex.mul_re,Complex.mul_im]
  let q := χ * p
  obtain ⟨hs,K,hK,hcK,h0⟩ := hc
  have hq : Test univ q := ⟨hs.mul hp,K,hK,hcK,fun t ht => by simp [q,h0 t ht]⟩
  have hqi : Integrable q := hq.1.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hcK (fun t ht => by simp [q,h0 t ht]))
  obtain ⟨hint,hz⟩ := h q hq
  by_cases hh : Integrable (fun η => test p η • d.K η)
  case neg => exact integral_undef hh
  have he : (fun η => test (p-q) η • d.K η) =
      (fun η => test p η • d.K η) - (fun η => test q η • d.K η) := by
    funext η
    have hph (f : ℝ → ℂ) (hf : Integrable f) : Integrable (fun t => phase t η * f t) := by
      apply hf.mono ((show Continuous (fun t => phase t η) by unfold phase; fun_prop
        ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      refine Eventually.of_forall fun t => ?_
      rw [Pi.mul_apply,norm_mul,phase,Complex.norm_exp]
      simp [Complex.mul_re,Complex.mul_im]
    simp only [Pi.sub_apply,test,mul_sub,integral_sub (hph p hi) (hph q hqi),sub_smul]
  have hx : ∀ t, (p-q) t ≠ 0 → 2*T ≤ |t| := by
    intro t ht
    apply le_of_not_gt
    intro hn
    exact ht (by simp [q,hχ t hn])
  have hres := support d hT (hi.sub hqi) hx (by rw [he]; exact hh.sub hint)
  rw [he,integral_sub' hh hint,hz,sub_zero] at hres
  exact hres

end
end OnePatch.Gaussian

#print axioms OnePatch.Gaussian.uniqueness
#print axioms OnePatch.Gaussian.packet_uniqueness
#print axioms OnePatch.Gaussian.compact_uniqueness
