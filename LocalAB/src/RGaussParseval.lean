import Packets
import FourierInversion

/-! Fourier conventions in Packets. Normalization and Parseval for integrable
frequency and physical inputs are proved from Fourier inversion and Fubini. -/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
open scoped FourierTransform ComplexConjugate
set_option maxHeartbeats 1300000

def jac (d : ℕ) : ℝ := (2 * π)^d

theorem jac_pos (d : ℕ) : 0 < jac d := by unfold jac; positivity

theorem analysis_eq (f : E → ℂ) (ξ : E) :
    analysis f ξ = 𝓕⁻ f ((2*π)⁻¹ • ξ) := by
  rw [analysis, Real.fourierIntegralInv_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [phase, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul, real_inner_comm, smul_eq_mul, mul_comm Complex.I]

theorem synthesis_eq (F : E → ℂ) (x : E) :
    synthesis F x = 𝓕 F ((2*π)⁻¹ • x) := by
  rw [synthesis, Real.fourierIntegral_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  dsimp only
  rw [phase, real_inner_smul_right, neg_mul, neg_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity),
    one_mul, inner_neg_left, smul_eq_mul, mul_comm Complex.I]

theorem analysis_continuous {f : E → ℂ} (hi : Integrable f) : Continuous (analysis f) := by
  simp_rw [show analysis f = _ from funext (analysis_eq f)]
  simp_rw [Real.fourierIntegralInv_eq_fourierIntegral_neg]
  exact (OnePatch.Angular.fourier_continuous hi).comp (by fun_prop : Continuous
    (fun ξ : E => -((2*π)⁻¹ • ξ)))

theorem synthesis_inversion {f : E → ℂ} (hc : Continuous f)
    (hi : Integrable f) (ha : Integrable (analysis f)) (x : E) :
    synthesis (analysis f) x = (jac (finrank ℝ E) : ℂ) * f x := by
  have he (ξ : E) : 𝓕 f ξ = analysis f ((-(2*π)) • ξ) := by
    rw [analysis_eq, Real.fourierIntegralInv_eq_fourierIntegral_neg, smul_smul,
      mul_neg, inv_mul_cancel₀ (by positivity), neg_smul, one_smul, neg_neg]
  have hj : Integrable (𝓕 f) := by
    rw [funext he]
    exact ha.comp_smul (neg_ne_zero.mpr (by positivity))
  let G := fun ξ : E => Complex.exp ((↑(-2 * π * ⟪ξ,x⟫) * Complex.I)) * 𝓕⁻ f ξ
  have hg : ∫ ξ, G ξ = f x := by
    rw [← congrFun (hc.fourier_inversion_inv hi hj) x]
    exact (Real.fourierIntegral_eq' (𝓕⁻ f) x).symm
  have ht := (volume : Measure E).integral_comp_inv_smul_of_nonneg G
    (show 0 ≤ 2*π by positivity)
  rw [hg, Complex.real_smul] at ht
  refine Eq.trans ?_ ht
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  dsimp only
  unfold G
  rw [analysis_eq, phase, inner_neg_left, real_inner_smul_left, neg_mul, neg_mul,
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_comm Complex.I]

theorem parseval_pair {f F : E → ℂ} (hi : Integrable f) (hF : Integrable F) :
    (∫ ξ, conj (analysis f ξ) * F ξ) = ∫ x, conj (f x) * synthesis F x := by
  let G := fun x ξ => conj (phase ξ x * f x) * F ξ
  have hg : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hm := hi.mul_prod hF
    have hp : Continuous (fun p : E × E => phase p.2 p.1) := by unfold phase; fun_prop
    have hh : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
      have hf := (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E))))
      have hq := (hF.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E))))
      exact (Complex.continuous_conj.comp_aestronglyMeasurable
        (hp.aestronglyMeasurable.mul hf)).mul hq
    apply hm.mono hh
    filter_upwards with p
    simp only [Function.uncurry, G, norm_mul, Complex.norm_conj, phase_norm, one_mul, le_refl]
  refine Eq.trans ?_ ((integral_integral_swap hg).symm.trans ?_)
  · simp only [analysis, G, integral_mul_const, integral_conj]
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    unfold synthesis G
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun ξ => ?_
    dsimp only
    rw [map_mul, phase, phase, inner_neg_left, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]
    ring

theorem analysis_sq {f : E → ℂ} (hc : Continuous f)
    (hi : Integrable f) (ha : Integrable (analysis f)) :
    (∫ ξ, ‖analysis f ξ‖ ^ 2) = jac (finrank ℝ E) * ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_complex_ofReal]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  rw [parseval_pair hi ha, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [synthesis_inversion hc hi ha x]
  ring

end
end OnePatch.Packets
