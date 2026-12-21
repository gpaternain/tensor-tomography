import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open Filter Set Topology MeasureTheory Real

/-!
# Gaussian regularization of inverse Fourier integrals

We first evaluate the scalar Gaussian integral for a complex linear
coefficient by differentiating in that coefficient. The proof uses the
real Gaussian integral. No contour displacement in frequency is needed.
-/

namespace OnePatch.Gaussian
noncomputable section

section Evaluation

/-- The integrand is entire in its second argument. -/
def wave (ε : ℝ) (u : ℂ) (x : ℝ) := Complex.exp (-ε * (x : ℂ)^2 + u * x)

private def major (ε R x : ℝ) := exp (R^2 / (2*ε)) * exp (-(ε/2) * x^2)

variable {ε : ℝ}

private theorem wave_le (he : 0 < ε) {u : ℂ} {R : ℝ} (hu : ‖u‖ ≤ R) (x : ℝ) :
    ‖wave ε u x‖ ≤ major ε R x := by
  rw [wave,major,Complex.norm_exp,← exp_add,exp_le_exp,Complex.add_re,← Complex.ofReal_pow,
    ← Complex.ofReal_neg,Complex.re_ofReal_mul,Complex.ofReal_re]
  have h : (u * x).re ≤ R * |x| := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hu (abs_nonneg x)
  have h' : R * |x| - ε/2*x^2 ≤ R^2/(2*ε) := by
    rw [le_div_iff₀ (by positivity)]
    have hs := sq_nonneg (R - ε*|x|)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith
  linarith

private theorem major_int (he : 0 < ε) (R : ℝ) : Integrable (major ε R) :=
  (integrable_exp_neg_mul_sq (half_pos he)).const_mul _

private theorem wave_int (he : 0 < ε) (u : ℂ) : Integrable (wave ε u) :=
  (major_int he ‖u‖).mono'
    (show Continuous (wave ε u) by unfold wave; fun_prop).aestronglyMeasurable
    (Eventually.of_forall (wave_le he le_rfl))

private theorem d_wave (ε : ℝ) (u : ℂ) (x : ℝ) :
    HasDerivAt (fun z => wave ε z x) (x * wave ε u x) u := by
  have hd := (((hasDerivAt_id' u).mul_const (x : ℂ)).const_add
    (-(ε : ℂ) * (x : ℂ)^2)).cexp
  simpa only [wave,one_mul,mul_comm (x : ℂ)] using hd

private theorem d_integral (he : 0 < ε) (u : ℂ) :
    Integrable (fun x : ℝ => x * wave ε u x) ∧
    HasDerivAt (fun z => ∫ x, wave ε z x) (∫ x : ℝ, x * wave ε u x) u := by
  let R := ‖u‖ + 1
  have hi : Integrable (fun x : ℝ => |x| * major ε R x) := by
    have h := (integrable_mul_exp_neg_mul_sq (half_pos he)).abs.const_mul (exp (R^2/(2*ε)))
    simpa only [major,abs_mul,abs_of_pos (exp_pos _),mul_left_comm] using h
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := wave ε)
    (F' := fun z x => x * wave ε z x) (x₀ := u) zero_lt_one
    (Eventually.of_forall fun z => (wave_int he z).aestronglyMeasurable) (wave_int he u)
    (show Continuous (fun x : ℝ => x * wave ε u x) by unfold wave; fun_prop).aestronglyMeasurable
    ?_ hi (Eventually.of_forall fun x z _ => d_wave ε z x)
  refine Eventually.of_forall fun x z hz => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hzu : ‖z‖ ≤ R := by
    rw [Metric.mem_ball,dist_eq_norm] at hz
    unfold R
    linarith [norm_sub_norm_le z u]
  exact mul_le_mul_of_nonneg_left (wave_le he hzu x) (abs_nonneg x)

/-- Integrating the spatial derivative gives the first order ODE for
the Gaussian Laplace transform. -/
private theorem first_moment (he : 0 < ε) (u : ℂ) :
    (∫ x : ℝ, x * wave ε u x) = (u / (2*ε)) * ∫ x, wave ε u x := by
  let f' (x : ℝ) := (-(2 : ℂ) * ε) * (x * wave ε u x) + u * wave ε u x
  have hd (x : ℝ) : HasDerivAt (wave ε u) (f' x) x := by
    have D := hasDerivAt_id' (x : ℂ)
    have h := ((((D.pow 2).const_mul (-(ε : ℂ))).add (D.const_mul u)).cexp).comp_ofReal
    convert h using 1
    unfold f' wave
    ring
  have h₁ := (d_integral he u).1.const_mul (-(2 : ℂ) * ε)
  have h₂ := (wave_int he u).const_mul u
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd (h₁.add h₂) (wave_int he u)
  unfold f' at hz
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hz
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  rw [div_mul_eq_mul_div,eq_div_iff (mul_ne_zero (by norm_num) hε)]
  linear_combination -hz

theorem gaussian (he : 0 < ε) (u : ℂ) :
    (∫ x, wave ε u x) = Complex.exp (u^2/(4*ε)) * (√(π/ε) : ℂ) := by
  let F (z : ℂ) := Complex.exp (-(z^2/(4*ε))) * ∫ x, wave ε z x
  have hε : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he.ne'
  have hd (z : ℂ) : HasDerivAt F 0 z := by
    have h := ((((hasDerivAt_id' z).pow 2).div_const (4*(ε : ℂ))).neg.cexp).mul
      (d_integral he z).2
    convert h using 1
    rw [first_moment he]
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) u 0
  have hi : (∫ x, wave ε 0 x) = (√(π/ε) : ℂ) := by
    rw [← integral_gaussian,← integral_complex_ofReal]
    simp [wave,Complex.ofReal_exp]
  unfold F at hc
  rw [hi] at hc
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
    neg_zero,Complex.exp_zero,one_mul,Complex.exp_neg] at hc
  rw [← hc,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end Evaluation

section Estimate
variable {ε T t : ℝ}

theorem gaussian_phase (he : 0 < ε) (w : ℂ) :
    (∫ x, wave ε (Complex.I*w) x) =
      Complex.exp (-(w^2)/(4*ε)) * (√(π/ε) : ℂ) := by
  rw [gaussian he,mul_pow,Complex.I_sq,neg_one_mul]

/-- Completing a real square gains a strict margin even at |t| = 2T. -/
theorem real_part_lower (hT : 0 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ T) (ht : 2*T ≤ |t|) :
    T^2 ≤ (((t : ℂ)-z)^2).re := by
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Complex.sq_norm,Complex.normSq_apply] at h₁
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 2*T by positivity) ht 2
  rw [sq_abs] at h₂
  simp only [sq,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,
    Complex.ofReal_im,zero_sub]
  nlinarith only [h₁,h₂,sq_nonneg (t - 2*z.re)]

def rate (T ε : ℝ) := √(π/ε) * exp (-(T^2)/(4*ε))

theorem gaussian_tail (he : 0 < ε) (hT : 0 ≤ T) {z : ℂ} (hz : ‖z‖ ≤ T)
    (ht : 2*T ≤ |t|) :
    ‖∫ x, wave ε (Complex.I*(t-z)) x‖ ≤ rate T ε := by
  rw [gaussian_phase he,norm_mul,Complex.norm_exp,Complex.norm_of_nonneg (sqrt_nonneg _),
    rate,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [exp_le_exp,show (4 : ℂ) * ε = ((4*ε : ℝ) : ℂ) by push_cast; rfl,
    div_eq_mul_inv, ← Complex.ofReal_inv,mul_comm,Complex.re_ofReal_mul,Complex.neg_re,
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg (real_part_lower hT hz ht)) (by positivity)

theorem rate_zero (hT : 0 < T) : Tendsto (rate T) (𝓝[>] 0) (𝓝 0) := by
  have hd := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (1/2 : ℝ) (T^2/4) (by positivity)).comp
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have hh := hd.const_mul (√π)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  change √π * (ε⁻¹ ^ (1/2 : ℝ) * exp (-(T^2/4) * ε⁻¹)) = _
  rw [rate,div_eq_mul_inv π,Real.sqrt_mul pi_pos.le,← Real.sqrt_eq_rpow,mul_assoc]
  have heq : -(T^2/4) * ε⁻¹ = -(T^2)/(4*ε) := by field_simp
  rw [heq]

end Estimate

section Contour

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {ε T : ℝ} {μ : Measure ℝ} [SFinite μ]

/-- The contour Jacobian and any constant normalizations can be
absorbed into the amplitude a. Lebesgue measure restricted to [0,2π]
gives the usual parametrized circle. -/
structure Data (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    (μ : Measure ℝ) (T : ℝ) where
  z : ℝ → ℂ
  a : ℝ → W
  point : Continuous z
  amplitude : Continuous a
  bound : ∀ θ, ‖z θ‖ ≤ T
  integrable : Integrable a μ

def Data.K (d : Data W μ T) (η : ℝ) :=
  ∫ θ, Complex.exp (-Complex.I * d.z θ * η) • d.a θ ∂μ

/-- Inverse Fourier integral with Gaussian cutoff. An overall 1/(2π)
is omitted throughout, since the desired conclusion is vanishing. -/
def inverse (K : ℝ → W) (ε t : ℝ) := ∫ η, wave ε (Complex.I*t) η • K η

private def innerWave (d : Data W μ T) (ε t η θ : ℝ) :=
  wave ε (Complex.I*(t-d.z θ)) η • d.a θ

variable (d : Data W μ T)

omit [CompleteSpace W] [SFinite μ] in
private theorem factor (ε t η : ℝ) :
    wave ε (Complex.I*t) η • d.K η = ∫ θ, innerWave d ε t η θ ∂μ := by
  rw [Data.K,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun θ => ?_
  dsimp only [innerWave,wave]
  rw [smul_smul,← Complex.exp_add]
  congr 2
  ring

omit [CompleteSpace W] [SFinite μ] in
private theorem integrable_inner (he : 0 < ε) (t : ℝ) :
    Integrable (Function.uncurry (innerWave d ε t)) (volume.prod μ) := by
  have hc : Continuous (Function.uncurry (innerWave d ε t)) := by
    have ha := d.amplitude
    have hz := d.point
    unfold Function.uncurry innerWave wave
    fun_prop
  apply ((major_int he (|t|+T)).mul_prod d.integrable.norm).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun ⟨η,θ⟩ => ?_
  change ‖wave ε (Complex.I*(t-d.z θ)) η • d.a θ‖ ≤ major ε (|t|+T) η * ‖d.a θ‖
  rw [norm_smul]
  apply mul_le_mul_of_nonneg_right (wave_le he _ η) (norm_nonneg _)
  rw [norm_mul,Complex.norm_I,one_mul]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add le_rfl (d.bound θ)

theorem inverse_swap (he : 0 < ε) (t : ℝ) :
    inverse d.K ε t =
    ∫ θ, (∫ η, wave ε (Complex.I*(t-d.z θ)) η) • d.a θ ∂μ := by
  unfold inverse
  simp_rw [factor]
  rw [integral_integral_swap (integrable_inner d he t)]
  simp only [innerWave,integral_smul_const]

theorem inverse_tail (he : 0 < ε) (hT : 0 ≤ T) {t : ℝ} (ht : 2*T ≤ |t|) :
    ‖inverse d.K ε t‖ ≤ rate T ε * ∫ θ, ‖d.a θ‖ ∂μ := by
  rw [inverse_swap d he,← integral_const_mul]
  apply norm_integral_le_of_norm_le (d.integrable.norm.const_mul _)
  refine Eventually.of_forall fun θ => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (gaussian_tail he hT (d.bound θ) ht) (norm_nonneg _)

/-- Uniformly small tails imply vanishing after testing against any
L¹ function carried by the exterior. -/
theorem exterior_limit (hT : 0 < T) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hs : ∀ t, ψ t ≠ 0 → 2*T ≤ |t|) :
    Tendsto (fun ε => ∫ t, ψ t • inverse d.K ε t) (𝓝[>] 0) (𝓝 0) := by
  have hlim := ((rate_zero hT).mul_const (∫ θ, ‖d.a θ‖ ∂μ)).const_mul (∫ t, ‖ψ t‖)
  rw [zero_mul, mul_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le (hψ.norm.mul_const _)
  refine Eventually.of_forall fun t => ?_
  by_cases h : ψ t = 0
  · simp [h]
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (inverse_tail d he hT.le (hs t h)) (norm_nonneg _)

end Contour

section Testing
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {ε T : ℝ} {μ : Measure ℝ} [SFinite μ]

/-- The positive sign gives the time test for the inverse transform. -/
def phase (t η : ℝ) := Complex.exp (Complex.I * t * η)

def test (ψ : ℝ → ℂ) (η : ℝ) := ∫ t, phase t η * ψ t

def damp (ε η : ℝ) : ℂ := (exp (-ε*η^2) : ℝ)

private theorem phase_norm (t η : ℝ) : ‖phase t η‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

private theorem wave_eq (ε t η : ℝ) : wave ε (Complex.I*t) η = phase t η * damp ε η := by
  unfold wave phase damp
  rw [Complex.ofReal_exp,← Complex.exp_add,add_comm]
  push_cast
  rfl

private theorem damp_integrable (d : Data W μ T) (he : 0 < ε) :
    Integrable (fun η => damp ε η • d.K η) := by
  have hi := (integrable_inner d he 0).integral_prod_left
  refine hi.congr (Eventually.of_forall fun η => ?_)
  change (∫ θ, innerWave d ε 0 η θ ∂μ) = _
  rw [← factor,wave_eq]
  simp [phase]

private def pairIntegrand (K : ℝ → W) (ψ : ℝ → ℂ) (ε t η : ℝ) :=
  phase t η • (ψ t • (damp ε η • K η))

variable {ψ : ℝ → ℂ}

private theorem pair_int (d : Data W μ T) (he : 0 < ε) (hψ : Integrable ψ) :
    Integrable (Function.uncurry (pairIntegrand d.K ψ ε)) (volume.prod volume) := by
  have hi := hψ.smul_prod (damp_integrable d he)
  have hc : Continuous (fun p : ℝ × ℝ => phase p.1 p.2) := by unfold phase; fun_prop
  apply hi.mono (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable)
  refine Eventually.of_forall fun ⟨t,η⟩ => ?_
  change ‖phase t η • (ψ t • (damp ε η • d.K η))‖ ≤ ‖ψ t • (damp ε η • d.K η)‖
  rw [norm_smul,phase_norm,one_mul]

variable [CompleteSpace W]

theorem pairing (d : Data W μ T) (he : 0 < ε) (hψ : Integrable ψ) :
    (∫ t, ψ t • inverse d.K ε t) =
      ∫ η, damp ε η • (test ψ η • d.K η) := by
  have h := integral_integral_swap (pair_int d he hψ)
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    change ψ t • inverse d.K ε t = ∫ η, pairIntegrand d.K ψ ε t η
    rw [inverse,← integral_smul]
    apply integral_congr_ae
    refine Eventually.of_forall fun η => ?_
    dsimp only [pairIntegrand]
    rw [wave_eq,mul_smul,smul_comm (ψ t) (phase t η)]
  · apply integral_congr_ae
    refine Eventually.of_forall fun η => ?_
    change (∫ t, pairIntegrand d.K ψ ε t η) = damp ε η • (test ψ η • d.K η)
    rw [test,smul_comm (damp ε η),← integral_smul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    exact (mul_smul (phase t η) (ψ t) (damp ε η • d.K η)).symm

omit [CompleteSpace W] in
theorem damp_limit {f : ℝ → W} (hf : Integrable f) :
    Tendsto (fun ε => ∫ η, damp ε η • f η) (𝓝[>] 0) (𝓝 (∫ η, f η)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun η => ‖f η‖) _ _ hf.norm
  · refine Eventually.of_forall fun η => ?_
    have hc : Continuous (fun ε => damp ε η • f η) := by unfold damp; fun_prop
    simpa [damp] using hc.continuousAt.continuousWithinAt
      (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  · refine Eventually.of_forall fun ε => ?_
    exact (show Continuous (damp ε) by unfold damp; fun_prop).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have hp : 0 < ε := he
    refine Eventually.of_forall fun η => ?_
    rw [norm_smul,damp,Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (sq_nonneg _)))

/-- A direct inverse-Fourier support criterion. For each exterior test
the only frequency-side assumption is integrability of the product of
its transform with K. No a priori distributional limit is needed. -/
theorem support (d : Data W μ T) (hT : 0 < T) (hψ : Integrable ψ)
    (hs : ∀ t, ψ t ≠ 0 → 2*T ≤ |t|)
    (hint : Integrable (fun η => test ψ η • d.K η)) :
    (∫ η, test ψ η • d.K η) = 0 := by
  apply tendsto_nhds_unique (damp_limit hint)
  refine (exterior_limit d hT hψ hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact pairing d he hψ

/-- A weighted L² version of the criterion. The weight may have
polynomial decay and the test transform carries its reciprocal. -/
theorem weighted_support (d : Data W μ T) (hT : 0 < T) (hψ : Integrable ψ)
    (hc : Continuous ψ) (hs : ∀ t, ψ t ≠ 0 → 2*T ≤ |t|)
    {w : ℝ → ℝ} (hw : ∀ η, w η ≠ 0)
    (hK : Integrable (fun η => (w η * ‖d.K η‖)^2))
    (hg : Integrable (fun η => (‖test ψ η‖ / w η)^2)) :
    (∫ η, test ψ η • d.K η) = 0 := by
  have h₁ : StronglyMeasurable (test ψ) := by
    have h : Continuous (fun p : ℝ × ℝ => phase p.2 p.1 * ψ p.2) := by
      unfold phase
      fun_prop
    exact h.stronglyMeasurable.integral_prod_right'
  have h₂ : StronglyMeasurable d.K := by
    have ha := d.amplitude
    have hz := d.point
    have h : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (-Complex.I * d.z p.2 * p.1) • d.a p.2) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right' (ν := μ)
  apply support d hT hψ hs
  apply (hK.add hg).mono' (h₁.smul h₂).aestronglyMeasurable
  refine Eventually.of_forall fun η => ?_
  rw [norm_smul]
  have he : ‖test ψ η‖ * ‖d.K η‖ = (w η * ‖d.K η‖) * (‖test ψ η‖ / w η) := by
    field_simp [hw η]
    ring
  change ‖test ψ η‖ * ‖d.K η‖ ≤ (w η * ‖d.K η‖)^2 + (‖test ψ η‖ / w η)^2
  rw [he]
  nlinarith only [sq_nonneg (w η * ‖d.K η‖ - ‖test ψ η‖ / w η),
    sq_nonneg (w η * ‖d.K η‖), sq_nonneg (‖test ψ η‖ / w η)]

end Testing
end
end OnePatch.Gaussian

#print axioms OnePatch.Gaussian.gaussian
#print axioms OnePatch.Gaussian.gaussian_tail
#print axioms OnePatch.Gaussian.inverse_tail
#print axioms OnePatch.Gaussian.exterior_limit
#print axioms OnePatch.Gaussian.support

#print axioms OnePatch.Gaussian.weighted_support
