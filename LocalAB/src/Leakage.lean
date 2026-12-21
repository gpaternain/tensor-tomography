import Gaussian
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular frequency leakage

An integral proof of the L¹ × L² convolution estimate, including
kernels that depend on the output point. The results apply to a
translation invariant measure in arbitrary finite dimension.
-/

open Filter MeasureTheory Real Set
namespace OnePatch.Leakage
noncomputable section

section Young

variable {E H : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem weighted {k u : E → ℝ} (hk : Integrable k μ)
    (hk₀ : ∀ y, 0 ≤ k y) (hu : Measurable u) (hu₀ : ∀ y, 0 ≤ u y)
    (h₂ : Integrable (fun y => k y * u y ^ 2) μ)
    (f : E → H) (hf : ∀ y, ‖f y‖ ≤ k y * u y) :
    ‖∫ y, f y ∂μ‖ ^ 2 ≤ (∫ y, k y ∂μ) * ∫ y, k y * u y ^ 2 ∂μ := by
  have h₁ : Integrable (fun y => k y * u y) μ := by
    apply (hk.add h₂).mono' (hk.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk₀ y) (hu₀ y))]
    change _ ≤ k y + k y * u y ^ 2
    linarith only [mul_nonneg (hk₀ y) (sq_nonneg (u y - 1)), mul_nonneg (hk₀ y) (hu₀ y)]
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_integral_le_of_norm_le h₁ (Eventually.of_forall hf)) 2).trans ?_
  let A := ∫ y, k y ∂μ
  let C := ∫ y, k y * u y ∂μ
  have hA : 0 ≤ A := integral_nonneg hk₀
  rcases hA.eq_or_lt with ha | ha
  · have hz := (integral_eq_zero_iff_of_nonneg hk₀ hk).mp ha.symm
    have hc : C = 0 := by
      unfold C
      rw [← integral_zero E ℝ]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      simp [hy]
    change C ^ 2 ≤ A * _
    rw [← ha, hc, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
  have hh : (∫ y, (2*A*C) * (k y * u y) ∂μ) ≤
      ∫ y, A ^ 2 * (k y * u y ^ 2) + C ^ 2 * k y ∂μ := by
    apply integral_mono (h₁.const_mul _) ((h₂.const_mul _).add (hk.const_mul _))
    intro y
    dsimp only [Pi.add_apply]
    linarith only [mul_nonneg (hk₀ y) (sq_nonneg (A*u y-C))]
  rw [integral_add (h₂.const_mul _) (hk.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul] at hh
  change 2*A*C*C ≤ A ^ 2 * _ + C ^ 2 * A at hh
  change C ^ 2 ≤ A * _
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh]

variable [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E]
  [SFinite μ] [Measure.IsAddRightInvariant μ]

/-- Pointwise domination by an L¹ kernel times a translated L² function
controls the squared norm of the integral, without regularity of the kernel. -/
theorem young {k u : E → ℝ} (hk : Integrable k μ) (hkm : Measurable k)
    (hk₀ : ∀ y, 0 ≤ k y) (hu : Measurable u) (hu₀ : ∀ y, 0 ≤ u y)
    (hu₂ : Integrable (fun z => u z ^ 2) μ)
    (f : E → E → H) (hm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ x y, ‖f x y‖ ≤ k y * u (x-y)) :
    Integrable (fun x => ‖∫ y, f x y ∂μ‖ ^ 2) μ ∧
      (∫ x, ‖∫ y, f x y ∂μ‖ ^ 2 ∂μ) ≤
        (∫ y, k y ∂μ) ^ 2 * ∫ z, u z ^ 2 ∂μ := by
  let g := fun x y : E => k y * u (x-y) ^ 2
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    have hgm : Measurable (Function.uncurry g) :=
      (hkm.comp measurable_snd).mul ((hu.comp (measurable_fst.sub measurable_snd)).pow_const 2)
    apply (integrable_prod_iff' hgm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun y => (hu₂.comp_sub_right y).const_mul (k y), ?_⟩
    apply (hk.mul_const (∫ z, u z ^ 2 ∂μ)).congr
    refine Eventually.of_forall fun y => ?_
    change _ = ∫ x, ‖k y * u (x-y) ^ 2‖ ∂μ
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk₀ y) (sq_nonneg _))]
    rw [integral_const_mul, integral_sub_right_eq_self (fun z => u z ^ 2) y]
  have hb : (fun x => ‖∫ y, f x y ∂μ‖ ^ 2) ≤ᵐ[μ]
      (fun x => (∫ y, k y ∂μ) * ∫ y, g x y ∂μ) := by
    filter_upwards [hg.prod_right_ae] with x hx
    exact weighted hk hk₀ (hu.comp (measurable_const.sub measurable_id))
      (fun _ => hu₀ _) hx (f x) (hf x)
  have hi : Integrable (fun x => ‖∫ y, f x y ∂μ‖ ^ 2) μ := by
    apply (hg.integral_prod_left.const_mul (∫ y, k y ∂μ)).mono'
      ((hm.integral_prod_right (ν := μ)).norm.measurable.pow_const 2).aestronglyMeasurable
    filter_upwards [hb] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hi, (integral_mono_ae hi (hg.integral_prod_left.const_mul _) hb).trans ?_⟩
  change (∫ x, (∫ y, k y ∂μ) * ∫ y, g x y ∂μ ∂μ) ≤ _
  rw [integral_const_mul, integral_integral_swap hg]
  unfold g
  simp_rw [integral_const_mul, integral_sub_right_eq_self (fun z => u z ^ 2)]
  rw [integral_mul_const, sq, mul_assoc]

end Young


section Leakage

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [SFinite μ] [Measure.IsAddRightInvariant μ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- Sharp projection onto frequencies of norm at most b. -/
def low (b : ℝ) (F : E → H) (x : E) : H := if ‖x‖ ≤ b then F x else 0

omit [NormedSpace ℝ H] [NormedSpace ℂ H] [SecondCountableTopology E] in
private theorem low_meas {F : E → H} (hF : StronglyMeasurable F) (b : ℝ) :
    StronglyMeasurable (low b F) :=
  hF.piecewise (measurableSet_le measurable_norm measurable_const) stronglyMeasurable_const

omit [NormedSpace ℝ H] [NormedSpace ℂ H] [SecondCountableTopology E]
    [SFinite μ] [Measure.IsAddRightInvariant μ] in
theorem low_integrable {F : E → H} (hF : StronglyMeasurable F) (b : ℝ)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    Integrable (fun z => ‖low b F z‖ ^ 2) μ := by
  refine h₂.mono' (((low_meas hF b).norm.measurable.pow_const 2).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  unfold low
  split
  · exact le_rfl
  · simp [sq_nonneg]

/-- The exponential factor comes from the gap between 2s and 4s.
Only the absolute Gaussian envelope of K enters, so arbitrary phases,
translations of the physical Gaussian and bounded amplitudes are allowed.
The result includes square integrability of the projected output. -/
theorem gaussian_leakage {a s C : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hgauss : Integrable (fun y : E => exp (-(a/2) * ‖y‖ ^ 2)) μ)
    {K : E → ℂ} (hK : StronglyMeasurable K)
    (hK' : ∀ y, ‖K y‖ ≤ C * exp (-a * ‖y‖ ^ 2))
    {F : E → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    let V := fun x => ∫ y, K y • F (x-y) ∂μ
    Integrable (fun x => ‖low (2*s) V x‖ ^ 2) μ ∧
      (∫ x, ‖low (2*s) V x‖ ^ 2 ∂μ) ≤
      (C * ∫ y : E, exp (-(a/2) * ‖y‖ ^ 2) ∂μ) ^ 2 *
        ((∫ z, ‖low (4*s) F z‖ ^ 2 ∂μ) +
          exp (-2*a*s^2) ^ 2 * ∫ z, ‖F z‖ ^ 2 ∂μ) := by
  intro V
  let δ := exp (-2*a*s^2)
  let k := fun y : E => C * exp (-(a/2) * ‖y‖ ^ 2)
  let u := fun z : E => if ‖z‖ ≤ 4*s then ‖F z‖ else δ * ‖F z‖
  let G := fun x y : E => if ‖x‖ ≤ 2*s then K y • F (x-y) else 0
  have hδ : 0 ≤ δ := (exp_pos _).le
  have hk₀ (y : E) : 0 ≤ k y := by unfold k; positivity
  have hkm : Measurable k := (show Continuous k by unfold k; fun_prop).measurable
  have hu₀ (z : E) : 0 ≤ u z := by unfold u; split <;> positivity
  have hu : Measurable u := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    hF.norm.measurable (measurable_const.mul hF.norm.measurable)
  have hu' (z : E) : u z ^ 2 ≤ ‖low (4*s) F z‖ ^ 2 + δ ^ 2 * ‖F z‖ ^ 2 := by
    unfold u low
    split
    · exact le_add_of_nonneg_right (by positivity)
    · simp [mul_pow]
  have hupper := (low_integrable hF (4*s) h₂).add (h₂.const_mul (δ^2))
  have hu₂ : Integrable (fun z => u z ^ 2) μ := by
    apply hupper.mono' (hu.pow_const 2).aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hu' z
  have hG : StronglyMeasurable (Function.uncurry G) :=
    ((hK.comp_measurable measurable_snd).smul
      (hF.comp_measurable (measurable_fst.sub measurable_snd))).piecewise
        (measurableSet_le (measurable_fst.norm) measurable_const) stronglyMeasurable_const
  have hbound (x y : E) : ‖G x y‖ ≤ k y * u (x-y) := by
    unfold G
    split
    · rename_i hx
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_right (hK' y) (norm_nonneg _)).trans ?_
      unfold u
      split
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hC
        rw [exp_le_exp]
        linarith only [mul_nonneg ha.le (sq_nonneg ‖y‖)]
      · rename_i hxy
        have hy : 2*s ≤ ‖y‖ := by linarith only [hx, hxy, norm_sub_le x y]
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold k δ
        rw [mul_assoc, ← exp_add]
        apply mul_le_mul_of_nonneg_left _ hC
        rw [exp_le_exp]
        linarith only [mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hy 2) ha.le]
    · rw [norm_zero]
      exact mul_nonneg (hk₀ _) (hu₀ _)
  have h := young (hgauss.const_mul C) hkm hk₀ hu hu₀ hu₂ G hG hbound
  have heq : low (2*s) V = fun x => ∫ y, G x y ∂μ := by
    funext x
    by_cases hx : ‖x‖ ≤ 2*s <;> simp [G, V, low, hx]
  rw [heq]
  refine ⟨h.1, h.2.trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi := integral_mono hu₂ hupper hu'
  simp only [Pi.add_apply, integral_add (low_integrable hF (4*s) h₂)
    (h₂.const_mul (δ ^ 2)), integral_const_mul] at hi
  exact hi

end Leakage


section Scaled

open Module

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The reference Gaussian is integrable with respect to any additive
Haar measure on a finite dimensional real normed space. -/
theorem gaussian_integrable : Integrable (fun y : E => exp (-‖y‖ ^ 2)) μ := by
  let d := finrank ℝ E + 1
  have hd : (finrank ℝ E : ℝ) < 2 * (d : ℝ) := by
    unfold d
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  have hi := integrable_rpow_neg_one_add_norm_sq (μ := μ) hd
  rw [show -(2 * (d : ℝ)) / 2 = -(d : ℝ) by ring] at hi
  apply (hi.const_mul (exp 1 * (d.factorial : ℝ))).mono'
    (show Continuous (fun y : E => exp (-‖y‖ ^ 2)) by fun_prop).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  have h := pow_div_factorial_le_exp (1 + ‖y‖ ^ 2) (by positivity) d
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), rpow_neg (by positivity),
    rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h' := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mp h) (exp_pos (-‖y‖ ^ 2)).le
  rwa [← mul_assoc, ← exp_add, show -‖y‖ ^ 2 + (1 + ‖y‖ ^ 2) = 1 by ring] at h'

/-- Normalization and decay are independent of the frequency width R.
For the tangent Gaussian in Section 3, R² = 8 C₀ N and s = AN. -/
theorem scaled_gaussian_leakage [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace ℂ H] {R s C : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (hC : 0 ≤ C)
    {K : E → ℂ} (hK : StronglyMeasurable K)
    (hK' : ∀ y, ‖K y‖ ≤ C / R ^ finrank ℝ E * exp (-(2 / R^2) * ‖y‖ ^ 2))
    {F : E → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    let V := fun x => ∫ y, K y • F (x-y) ∂μ
    Integrable (fun x => ‖low (2*s) V x‖ ^ 2) μ ∧
      (∫ x, ‖low (2*s) V x‖ ^ 2 ∂μ) ≤
        (C * ∫ y : E, exp (-‖y‖ ^ 2) ∂μ) ^ 2 *
        ((∫ z, ‖low (4*s) F z‖ ^ 2 ∂μ) +
          exp (-4*(s/R)^2) ^ 2 * ∫ z, ‖F z‖ ^ 2 ∂μ) := by
  have hfun : (fun y : E => exp (-(2 / R^2 / 2) * ‖y‖ ^ 2)) =
      fun y : E => exp (-‖R⁻¹ • y‖ ^ 2) := by
    funext y
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    congr 1
    field_simp
    ring
  have hg := (gaussian_integrable μ).comp_smul (inv_ne_zero hR.ne')
  rw [← hfun] at hg
  have h := gaussian_leakage (a := 2/R^2) (by positivity) hs
    (C := C/R^finrank ℝ E) (by positivity) hg hK hK' hF h₂
  have hmass := μ.integral_comp_inv_smul_of_nonneg (fun y : E => exp (-‖y‖ ^ 2)) hR.le
  rw [← hfun, smul_eq_mul] at hmass
  rw [hmass, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne'),
    show -2*(2/R^2)*s^2 = -4*(s/R)^2 by field_simp; ring_nf; simp] at h
  exact h

end Scaled


section Commutator

open Module

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- Integral kernel of [J,b] where J is convolution and b is multiplication. -/
def comm (μ : Measure E) (K : E → ℂ) (b : E → ℝ) (F : E → H) (x : E) :=
  ∫ y, K y • ((b (x-y) - b x) • F (x-y)) ∂μ

omit [BorelSpace E] in
theorem comm_eq [SMulCommClass ℂ ℝ H] {μ : Measure E}
    (K : E → ℂ) (b : E → ℝ) (F : E → H) (x : E)
    (hi : Integrable (fun y => K y • (b (x-y) • F (x-y))) μ)
    (hj : Integrable (fun y => K y • F (x-y)) μ) :
    comm μ K b F x =
      (∫ y, K y • (b (x-y) • F (x-y)) ∂μ) - b x • ∫ y, K y • F (x-y) ∂μ := by
  have hs : Integrable (fun y => b x • K y • F (x-y)) μ := hj.smul (b x)
  rw [← integral_smul, ← integral_sub hi hs]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.sub_apply, sub_smul, smul_sub, smul_comm (K y) (b x)]

/-- L² commutator bound from the Lipschitz constant and the absolute
first moment of the convolution kernel. -/
theorem commutator [SecondCountableTopology E] {μ : Measure E}
    [SFinite μ] [Measure.IsAddRightInvariant μ]
    {K : E → ℂ} (hK : StronglyMeasurable K)
    (hM : Integrable (fun y => ‖y‖ * ‖K y‖) μ)
    {b : E → ℝ} (hb : Measurable b) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x z, ‖b z - b x‖ ≤ L * ‖z-x‖)
    {F : E → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    Integrable (fun x => ‖comm μ K b F x‖ ^ 2) μ ∧
      (∫ x, ‖comm μ K b F x‖ ^ 2 ∂μ) ≤
        (L * ∫ y, ‖y‖ * ‖K y‖ ∂μ) ^ 2 * ∫ z, ‖F z‖ ^ 2 ∂μ := by
  let G := fun x y : E => K y • ((b (x-y) - b x) • F (x-y))
  have hG : StronglyMeasurable (Function.uncurry G) :=
    (hK.comp_measurable measurable_snd).smul
      (((hb.comp (measurable_fst.sub measurable_snd)).sub (hb.comp measurable_fst)).stronglyMeasurable.smul
        (hF.comp_measurable (measurable_fst.sub measurable_snd)))
  have hbound (x y : E) : ‖G x y‖ ≤ L * (‖y‖ * ‖K y‖) * ‖F (x-y)‖ := by
    unfold G
    rw [norm_smul, norm_smul]
    have h := hlip x (x-y)
    rw [sub_right_comm, sub_self, zero_sub, norm_neg] at h
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
      (norm_nonneg _)) (norm_nonneg _)).trans ?_
    exact le_of_eq (by ring)
  have h := young (hM.const_mul L)
    (measurable_const.mul (measurable_norm.mul hK.norm.measurable))
    (fun _ => by positivity) hF.norm.measurable (fun _ => norm_nonneg _)
    h₂ G hG hbound
  rw [integral_const_mul] at h
  exact h

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Kernel at spatial scale 1/s. -/
def rescale (s : ℝ) (K : E → ℂ) (x : E) : ℂ :=
  ((s ^ finrank ℝ E : ℝ) : ℂ) * K (s • x)

theorem moment_rescale {μ : Measure E} [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) {K : E → ℂ} (hM : Integrable (fun y => ‖y‖ * ‖K y‖) μ) :
    Integrable (fun y => ‖y‖ * ‖rescale s K y‖) μ ∧
      (∫ y, ‖y‖ * ‖rescale s K y‖ ∂μ) = s⁻¹ * ∫ y, ‖y‖ * ‖K y‖ ∂μ := by
  have he : (fun y => ‖y‖ * ‖rescale s K y‖) =
      fun y => (s ^ finrank ℝ E / s) * (‖s • y‖ * ‖K (s • y)‖) := by
    funext y
    rw [rescale, norm_mul, Complex.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_eq_abs, abs_of_pos hs]
    field_simp
    ring
  rw [he]
  refine ⟨(hM.comp_smul hs.ne').const_mul _, ?_⟩
  rw [integral_const_mul,
    μ.integral_comp_smul_of_nonneg (fun z => ‖z‖ * ‖K z‖) s (hR := hs.le), smul_eq_mul]
  field_simp
  ring

end Commutator


section Average

open Module

variable {E Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

/-- The integral of the modulated Gaussians over the bounded set of
centres. The phase can vary with the centre. The Fourier envelope need
only hold under the centre integral. -/
theorem averaged_gaussian_leakage (μ : Measure E) [μ.IsAddHaarMeasure]
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s)
    {c : Y → ℝ} (hc : Integrable c ν) (hc₀ : ∀ y, 0 ≤ c y)
    (K : Y → E → ℂ) (hK : StronglyMeasurable (Function.uncurry K))
    (hK' : ∀ y z, ‖K y z‖ ≤ c y / R ^ finrank ℝ E * exp (-(2 / R^2) * ‖z‖ ^ 2))
    {F : E → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    let V := fun x => ∫ z, (∫ y, K y z ∂ν) • F (x-z) ∂μ
    Integrable (fun x => ‖low (2*s) V x‖ ^ 2) μ ∧
      (∫ x, ‖low (2*s) V x‖ ^ 2 ∂μ) ≤
        ((∫ y, c y ∂ν) * ∫ z : E, exp (-‖z‖ ^ 2) ∂μ) ^ 2 *
        ((∫ z, ‖low (4*s) F z‖ ^ 2 ∂μ) +
          exp (-4*(s/R)^2) ^ 2 * ∫ z, ‖F z‖ ^ 2 ∂μ) := by
  refine scaled_gaussian_leakage μ hR hs (integral_nonneg hc₀)
    (hK.integral_prod_left (μ := ν)) (fun z => ?_) hF h₂
  rw [← integral_div, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((hc.div_const _).mul_const _)
    (Eventually.of_forall fun y => hK' y z)

/-- With a bounded input, Fubini identifies the output above with the
average of the single-centre convolution outputs. -/
theorem average_swap [CompleteSpace H] (μ : Measure E) [μ.IsAddHaarMeasure]
    {R : ℝ} (hR : 0 < R) {c : Y → ℝ} (hc : Integrable c ν)
    (K : Y → E → ℂ) (hK : StronglyMeasurable (Function.uncurry K))
    (hK' : ∀ y z, ‖K y z‖ ≤ c y / R ^ finrank ℝ E * exp (-(2 / R^2) * ‖z‖ ^ 2))
    {F : E → H} (hF : StronglyMeasurable F)
    {B : ℝ} (hb : ∀ z, ‖F z‖ ≤ B) (x : E) :
    (∫ y, ∫ z, K y z • F (x-z) ∂μ ∂ν) =
      ∫ z, (∫ y, K y z ∂ν) • F (x-z) ∂μ := by
  let G := fun y z => K y z • F (x-z)
  have hi : Integrable (Function.uncurry G) (ν.prod μ) := by
    have hgm : StronglyMeasurable (Function.uncurry G) :=
      hK.smul (hF.comp_measurable (measurable_const.sub measurable_snd))
    have hg := (gaussian_integrable μ).comp_smul (inv_ne_zero hR.ne')
    refine ((hc.div_const (R ^ finrank ℝ E)).mul_prod (hg.mul_const B)).mono'
      hgm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ⟨y,z⟩ => ?_
    change ‖K y z • F (x-z)‖ ≤ c y / R ^ finrank ℝ E * (exp (-‖R⁻¹ • z‖ ^ 2) * B)
    rw [norm_smul, ← mul_assoc]
    have hcy : 0 ≤ c y / R ^ finrank ℝ E :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK' y z)) (exp_pos _)
    refine mul_le_mul ((hK' y z).trans ?_) (hb _) (norm_nonneg _) (mul_nonneg hcy (exp_pos _).le)
    apply mul_le_mul_of_nonneg_left _ hcy
    rw [exp_le_exp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    rw [mul_pow, inv_pow]
    field_simp
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    linarith only [sq_nonneg ‖z‖]
  rw [show (∫ y, ∫ z, K y z • F (x-z) ∂μ ∂ν) =
      ∫ z, ∫ y, K y z • F (x-z) ∂ν ∂μ from integral_integral_swap hi]
  simp only [integral_smul_const]

end Average


section GaussianWave

/-- The one-dimensional Fourier kernel of a translated Gaussian. A
translation in the physical variable introduces a unimodular phase. -/
def packet (ε c ξ : ℝ) : ℂ :=
  Gaussian.phase c ξ * ∫ x, Gaussian.wave ε (Complex.I * ξ) x

theorem packet_norm {ε : ℝ} (he : 0 < ε) (c ξ : ℝ) :
    ‖packet ε c ξ‖ = √(π / ε) * exp (-(1 / (4*ε)) * ‖ξ‖ ^ 2) := by
  rw [packet, Gaussian.gaussian_phase he, norm_mul, norm_mul,
    Complex.norm_of_nonneg (sqrt_nonneg _), Gaussian.phase, Complex.norm_exp,
    Complex.norm_exp, Real.norm_eq_abs, sq_abs]
  have hp : (Complex.I * c * ξ).re = 0 := by simp [Complex.mul_re]
  rw [hp, exp_zero, one_mul, mul_comm]
  congr 2
  rw [show (4 : ℂ) * ε = ((4*ε : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
  ring

theorem packet_continuous {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    Continuous (packet ε c) := by
  have h : packet ε c = fun ξ : ℝ => Gaussian.phase c ξ *
      (Complex.exp (-((ξ : ℂ)^2)/(4*ε)) * (√(π/ε) : ℂ)) := by
    funext ξ
    rw [packet, Gaussian.gaussian_phase he]
  rw [h]
  unfold Gaussian.phase
  fun_prop

end GaussianWave


/-- Direct one-dimensional specialization for the actual oscillatory
Gaussian integral. The 1/(2π) normalization of Fourier convolution
is omitted. The squared tail coefficient is exp(-s²/ε). -/
theorem packet_leakage {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedSpace ℂ H] {ε s : ℝ} (he : 0 < ε) (hs : 0 ≤ s) (c : ℝ)
    {F : ℝ → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) :
    let V := fun x => ∫ y, packet ε c y • F (x-y)
    Integrable (fun x => ‖low (2*s) V x‖ ^ 2) ∧
      (∫ x, ‖low (2*s) V x‖ ^ 2) ≤ 8 * π ^ 2 *
        ((∫ z, ‖low (4*s) F z‖ ^ 2) +
          exp (-s^2/ε) * ∫ z, ‖F z‖ ^ 2) := by
  let a := 1 / (4 * ε)
  have ha : 0 < a := by unfold a; positivity
  have hi : Integrable (fun y : ℝ => exp (-(a/2) * ‖y‖ ^ 2)) := by
    simp only [Real.norm_eq_abs, sq_abs]
    exact integrable_exp_neg_mul_sq (half_pos ha)
  have h := gaussian_leakage ha hs (sqrt_nonneg (π/ε)) hi
    (packet_continuous he c).stronglyMeasurable (fun y => (packet_norm he c y).le) hF h₂
  have hmass : (√(π/ε) * ∫ y : ℝ, exp (-(a/2) * ‖y‖ ^ 2)) ^ 2 = 8 * π ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [integral_gaussian, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    unfold a
    field_simp
    ring
  have htail : exp (-2*a*s^2) ^ 2 = exp (-s^2/ε) := by
    rw [sq, ← exp_add]
    congr 1
    unfold a
    field_simp
    ring
  rw [hmass, htail] at h
  exact h

end
end OnePatch.Leakage
