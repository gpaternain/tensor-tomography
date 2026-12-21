import Leakage
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Fourier transform of the tangent Gaussians

Use the plus sign in analysis and minus sign in synthesis. We leave both
integrals unnormalised. The product identity below therefore has no
additional Fourier constants. The frequency profile in the application
absorbs the normalisation of Fourier inversion.
-/

open MeasureTheory MeasureTheory.Measure Filter Module Real Set
open scoped RealInnerProductSpace

namespace OnePatch.Packets
noncomputable section

section Transform

/-- Fubini for a finite product of scalar factors. We only need real
coordinate domains, as in mathlib's integral_fin_nat_prod_eq_prod. -/
private theorem coordinate_product {n : ℕ} (g : Fin n → ℝ → ℂ) :
    (∫ x : Fin n → ℝ, ∏ i, g i (x i)) = ∏ i, ∫ x, g i x := by
  induction n with
  | zero => simp [volume_pi, measureReal_def]
  | succ n ih =>
    have h := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).symm
    calc
      _ = ∫ x : ℝ × (Fin n → ℝ), g 0 x.1 * ∏ i : Fin n, g i.succ (x.2 i) := by
        rw [volume_pi, ← h.integral_comp']
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          volume_eq_prod, volume_pi, cast_eq, Fin.cons_zero]
      _ = (∫ x, g 0 x) * ∏ i : Fin n, ∫ x, g i.succ x := by
        rw [← ih (fun i => g i.succ), ← integral_prod_mul, volume_eq_prod]
      _ = _ := (Fin.prod_univ_succ (fun i => ∫ x, g i x)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def phase (ξ x : E) : ℂ := Complex.exp (Complex.I * (⟪ξ,x⟫ : ℂ))

theorem phase_norm (ξ x : E) : ‖phase ξ x‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

def bell (ε : ℝ) (c x : E) := exp (-ε * ‖x - c‖ ^ 2)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def analysis (f : E → ℂ) (ξ : E) : ℂ := ∫ x, phase ξ x * f x

def kernel (ε : ℝ) (c ξ : E) : ℂ := analysis (fun x => (bell ε c x : ℂ)) ξ

private theorem coordinates {n : ℕ} (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    kernel ε 0 ξ = ∏ i : Fin n, ∫ x, Gaussian.wave ε (Complex.I * ξ i) x := by
  unfold kernel analysis
  have hp : MeasurePreserving (EuclideanSpace.measurableEquiv (Fin n)).symm volume volume :=
    PiLp.volume_preserving_equiv_symm (Fin n)
  rw [← hp.integral_comp',
    ← coordinate_product (fun i : Fin n => Gaussian.wave ε (Complex.I * ξ i))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [phase, bell, sub_zero, Complex.ofReal_exp, ← Complex.exp_add, Gaussian.wave,
    ← Complex.exp_sum, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply,
    EuclideanSpace.coe_measurableEquiv_symm, WithLp.equiv_symm_pi_apply,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Finset.mul_sum,
    Finset.sum_add_distrib]
  rw [add_comm]
  simp [mul_assoc, mul_comm, mul_left_comm]

private theorem coordinate_norm {n : ℕ} {ε : ℝ} (he : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖kernel ε 0 ξ‖ = √(π/ε) ^ n * exp (-(1/(4*ε)) * ‖ξ‖ ^ 2) := by
  rw [coordinates, norm_prod]
  simp_rw [show ∀ t : ℝ, ‖∫ x, Gaussian.wave ε (Complex.I * t) x‖ =
      √(π/ε) * exp (-(1/(4*ε)) * ‖t‖ ^ 2) from fun t => by
        simpa [Leakage.packet, Gaussian.phase] using Leakage.packet_norm he 0 t]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]

theorem centred {ε : ℝ} (he : 0 < ε) (ξ : E) :
    ‖kernel ε 0 ξ‖ = √(π/ε) ^ finrank ℝ E * exp (-(1/(4*ε)) * ‖ξ‖ ^ 2) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  have h : kernel ε 0 ξ = kernel ε 0 (e ξ) := by
    unfold kernel analysis
    rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
    simp [phase, bell, e.inner_map_map]
  rw [h, coordinate_norm he, e.norm_map]

theorem translated (ε : ℝ) (c ξ : E) :
    kernel ε c ξ = phase ξ c * kernel ε 0 ξ := by
  unfold kernel analysis
  rw [← integral_add_right_eq_self (μ := volume)
      (fun x => phase ξ x * (bell ε c x : ℂ)) c, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [phase, bell, add_sub_cancel_right, sub_zero, inner_add_right,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

theorem kernel_norm {ε : ℝ} (he : 0 < ε) (c ξ : E) :
    ‖kernel ε c ξ‖ = √(π/ε) ^ finrank ℝ E * exp (-(1/(4*ε)) * ‖ξ‖ ^ 2) := by
  rw [translated, norm_mul, phase_norm, one_mul, centred he]

end Transform


section Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def synthesis (F : E → ℂ) (x : E) : ℂ := ∫ ξ, phase (-ξ) x * F ξ

theorem bell_integrable {ε : ℝ} (he : 0 < ε) (c : E) : Integrable (bell ε c) := by
  have h := (Leakage.gaussian_integrable (volume : Measure E)).comp_smul
    (Real.sqrt_pos.mpr he).ne'
  apply (h.comp_sub_right c).congr
  refine Eventually.of_forall fun x => ?_
  change exp (-‖√ε • (x-c)‖ ^ 2) = _
  rw [bell, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),
    mul_pow, Real.sq_sqrt he.le, neg_mul]

/-- Exact product rule for an integrable multiplier and a synthesized
frequency profile. All integrals are Bochner integrals. -/
theorem product {g F : E → ℂ} (hg : Integrable g) (hF : Integrable F) (ξ : E) :
    analysis (fun x => g x * synthesis F x) ξ =
      ∫ z, analysis g z * F (ξ-z) := by
  let G := fun x η : E => phase (ξ-η) x * g x * F η
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hp : Continuous (fun p : E × E => phase (ξ-p.2) p.1) := by
      unfold phase
      fun_prop
    have hm := hp.aestronglyMeasurable (μ := volume.prod volume)
    have h := hg.mul_prod hF
    have eq : Function.uncurry G =
        (fun p : E × E => phase (ξ-p.2) p.1) * (fun p => g p.1 * F p.2) := by
      funext p
      exact mul_assoc _ _ _
    rw [eq]
    apply h.mono (hm.mul h.aestronglyMeasurable)
    refine Eventually.of_forall fun p => ?_
    change ‖phase (ξ-p.2) p.1 * (g p.1 * F p.2)‖ ≤ ‖g p.1 * F p.2‖
    rw [norm_mul, phase_norm, one_mul]
  refine Eq.trans ?_ ((integral_integral_swap hi).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change phase ξ x * (g x * synthesis F x) = ∫ η, G x η
    rw [synthesis, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun η => ?_
    have hh : phase (ξ-η) x = phase ξ x * phase (-η) x := by
      rw [sub_eq_add_neg]
      unfold phase
      rw [inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
    unfold G
    rw [hh]
    ring
  · rw [← integral_sub_left_eq_self (fun z => analysis g z * F (ξ-z)) volume ξ]
    apply integral_congr_ae
    refine Eventually.of_forall fun η => ?_
    simp only [G, integral_mul_const, sub_sub_cancel, analysis]

end Product


section Tangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coefficient b is ψ(y), and a is its slope gradient at y. -/
def tangent (C b : ℝ) (a y x : E) : ℝ := b + ⟪a,x-y⟫ - C * ‖x-y‖ ^ 2

def centre (C : ℝ) (a y : E) := y + (2*C)⁻¹ • a

/-- Completion of the square uses no analyticity of the original weight. -/
theorem tangent_eq {C : ℝ} (hC : 0 < C) (b : ℝ) (a y x : E) :
    tangent C b a y x = tangent C b a y (centre C a y) - C * ‖x - centre C a y‖ ^ 2 := by
  unfold tangent centre
  rw [add_sub_cancel_left, ← sub_sub, norm_sub_sq_real (x-y) ((2*C)⁻¹ • a), real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_comm a (x-y)]
  field_simp
  ring

def weight (N C b : ℝ) (a y x : E) : ℂ := (exp (N * tangent C b a y x) : ℂ)

theorem weight_eq {C : ℝ} (hC : 0 < C) (N b : ℝ) (a y x : E) :
    weight N C b a y x = weight N C b a y (centre C a y) *
      (bell (N*C) (centre C a y) x : ℂ) := by
  unfold weight bell
  rw [tangent_eq hC b a y x, ← Complex.ofReal_mul, ← exp_add]
  congr 2
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weight_integrable {C N : ℝ} (hC : 0 < C) (hN : 0 < N) (b : ℝ) (a y : E) :
    Integrable (weight N C b a y) := by
  have hi : Integrable (fun x => (bell (N*C) (centre C a y) x : ℂ)) :=
    (bell_integrable (mul_pos hN hC) (centre C a y)).ofReal
  exact (hi.const_mul (weight N C b a y (centre C a y))).congr
    (Eventually.of_forall fun x => (weight_eq hC N b a y x).symm)

theorem fourier_tangent {C N b : ℝ} {a y : E} (hC : 0 < C) (hN : 0 < N)
    (hmax : ∀ x, tangent C b a y x ≤ 0) (ξ : E) :
    ‖analysis (weight N C b a y) ξ‖ ≤
      √(π/(N*C)) ^ finrank ℝ E * exp (-(1/(4*(N*C))) * ‖ξ‖ ^ 2) := by
  let c := centre C a y
  have he : analysis (weight N C b a y) ξ =
      weight N C b a y c * kernel (N*C) c ξ := by
    unfold kernel analysis
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [weight_eq hC N b a y x]
    unfold c
    ring
  have hw : ‖weight N C b a y c‖ ≤ 1 := by
    rw [weight, Complex.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le (hmax c))
  rw [he, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans_eq
    (kernel_norm (mul_pos hN hC) c ξ)

theorem gaussian_mass {ε : ℝ} (he : 0 < ε) :
    (∫ x : E, exp (-ε * ‖x‖ ^ 2)) = √(π/ε) ^ finrank ℝ E := by
  have h := centred he (0 : E)
  have heq : kernel ε 0 (0 : E) = Complex.ofReal (∫ x : E, exp (-ε * ‖x‖ ^ 2)) := by
    unfold kernel analysis
    rw [← integral_complex_ofReal]
    simp [phase, bell]
  rw [heq, Complex.norm_of_nonneg (integral_nonneg (fun _ => (exp_pos _).le))] at h
  simpa using h

/-- Frequency analysis of a physical-space packet times the synthesized
input F. This is exactly the Gaussian leakage step at one centre y. -/
def output (N C b : ℝ) (a y : E) (F : E → ℂ) :=
  analysis (fun x => weight N C b a y x * synthesis F x)

theorem output_eq {C N : ℝ} (hC : 0 < C) (hN : 0 < N) (b : ℝ) (a y : E)
    {F : E → ℂ} (hF : Integrable F) (ξ : E) :
    output N C b a y F ξ =
      ∫ z, analysis (weight N C b a y) z * F (ξ-z) :=
  product (weight_integrable hC hN b a y) hF ξ

theorem tangent_leakage {C N s b : ℝ} {a y : E} (hC : 0 < C) (hN : 0 < N)
    (hs : 0 ≤ s) (hmax : ∀ x, tangent C b a y x ≤ 0)
    {F : E → ℂ} (hm : StronglyMeasurable F) (hF : Integrable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) :
    let V := output N C b a y F
    Integrable (fun x => ‖Leakage.low (2*s) V x‖ ^ 2) ∧
      (∫ x, ‖Leakage.low (2*s) V x‖ ^ 2) ≤ (8 * π ^ 2) ^ finrank ℝ E *
        ((∫ z, ‖Leakage.low (4*s) F z‖ ^ 2) +
          exp (-s^2/(N*C)) * ∫ z, ‖F z‖ ^ 2) := by
  let d := 1/(4*(N*C))
  have hd : 0 < d := by unfold d; positivity
  have hg : Integrable (fun y : E => exp (-(d/2) * ‖y‖ ^ 2)) := by
    have hi := bell_integrable (half_pos hd) (0 : E)
    unfold bell at hi
    simpa using hi
  have hk : StronglyMeasurable (analysis (weight N C b a y)) := by
    have hc : Continuous (fun p : E × E => phase p.1 p.2 * weight N C b a y p.2) := by
      unfold phase weight tangent
      fun_prop
    exact hc.stronglyMeasurable.integral_prod_right' (ν := volume)
  have h := Leakage.gaussian_leakage hd hs
    (C := √(π/(N*C)) ^ finrank ℝ E) (by positivity) hg hk
    (fourier_tangent hC hN hmax) hm h₂
  have hconst : (√(π/(N*C)) ^ finrank ℝ E *
      ∫ x : E, exp (-(d/2) * ‖x‖ ^ 2)) ^ 2 = (8 * π ^ 2) ^ finrank ℝ E := by
    rw [gaussian_mass (half_pos hd), ← mul_pow, ← pow_mul, mul_comm (finrank ℝ E),
      pow_mul, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    congr 1
    unfold d
    field_simp
    ring
  have htail : exp (-2*d*s^2) ^ 2 = exp (-s^2/(N*C)) := by
    rw [sq, ← exp_add]
    congr 1
    unfold d
    field_simp
    ring
  have hv : output N C b a y F =
      fun x => ∫ z, analysis (weight N C b a y) z * F (x-z) :=
    funext (output_eq hC hN b a y hF)
  rw [hconst, htail] at h
  rw [hv]
  exact h

end Tangent



section CentreIntegral

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Leakage for an entire family of tangent packets, with the centre
averaged *before* taking the output L² norm. Parametrizing by Y permits
restriction to a set of admissible centres or insertion of a cutoff
density into the measure. -/
theorem family_leakage (ν : Measure Y) [IsFiniteMeasure ν]
    {C N s : ℝ} (hC : 0 < C) (hN : 0 < N) (hs : 0 ≤ s)
    {b : Y → ℝ} {a y : Y → E}
    (hb : Continuous b) (ha : Continuous a) (hy : Continuous y)
    (hmax : ∀ t x, tangent C (b t) (a t) (y t) x ≤ 0)
    {F : E → ℂ} (hm : StronglyMeasurable F) (hF : Integrable F)
    (h₂ : Integrable (fun z => ‖F z‖ ^ 2)) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B) :
    let V := fun x => ∫ t, output N C (b t) (a t) (y t) F x ∂ν
    Integrable (fun x => ‖Leakage.low (2*s) V x‖ ^ 2) ∧
      (∫ x, ‖Leakage.low (2*s) V x‖ ^ 2) ≤
        ((ν.real univ) * √(8 * π) ^ finrank ℝ E * √π ^ finrank ℝ E) ^ 2 *
        ((∫ z, ‖Leakage.low (4*s) F z‖ ^ 2) +
          exp (-s^2/(N*C)) * ∫ z, ‖F z‖ ^ 2) := by
  let R := √(8*(N*C))
  have hR : 0 < R := by unfold R; positivity
  have hR₂ : R ^ 2 = 8*(N*C) := Real.sq_sqrt (by positivity)
  let K := fun t => analysis (weight N C (b t) (a t) (y t))
  have hk : StronglyMeasurable (Function.uncurry K) := by
    have hc : Continuous (fun p : (Y × E) × E =>
        phase p.1.2 p.2 * weight N C (b p.1.1) (a p.1.1) (y p.1.1) p.2) := by
      unfold phase weight tangent
      fun_prop
    exact hc.stronglyMeasurable.integral_prod_right' (ν := volume)
  let c := fun _ : Y => √(8 * π) ^ finrank ℝ E
  have hi : Integrable c ν := integrable_const _
  have henv (t : Y) (z : E) :
      ‖K t z‖ ≤ c t / R ^ finrank ℝ E * exp (-(2/R^2) * ‖z‖ ^ 2) := by
    have hw : 2/R^2 = 1/(4*(N*C)) := by rw [hR₂]; field_simp; ring
    have hc : c t / R ^ finrank ℝ E = √(π/(N*C)) ^ finrank ℝ E := by
      unfold c R
      rw [← div_pow, ← Real.sqrt_div (by positivity)]
      congr 2
      field_simp
      ring
    rw [hw, hc]
    exact fourier_tangent hC hN (hmax t) z
  have h := Leakage.averaged_gaussian_leakage volume hR hs hi
    (fun _ => by unfold c; positivity) K hk henv hm h₂
  have hv : (fun x => ∫ t, output N C (b t) (a t) (y t) F x ∂ν) =
      fun x => ∫ z, (∫ t, K t z ∂ν) • F (x-z) := by
    funext x
    rw [← Leakage.average_swap volume hR hi K hk henv hm hB x]
    exact integral_congr_ae (Eventually.of_forall fun t => output_eq hC hN _ _ _ hF x)
  have htail : exp (-4*(s/R)^2) ^ 2 = exp (-s^2/(N*C)) := by
    rw [sq, ← exp_add, div_pow, hR₂]
    congr 1
    field_simp
    ring
  have hg : (∫ z : E, exp (-‖z‖ ^ 2)) = √π ^ finrank ℝ E := by
    simpa using (gaussian_mass (E := E) zero_lt_one)
  rw [htail, hg, show (∫ t, c t ∂ν) = ν.real univ * √(8 * π) ^ finrank ℝ E by
    rw [show c = fun _ : Y => √(8 * π) ^ finrank ℝ E from rfl, integral_const,
      smul_eq_mul]] at h
  rw [hv]
  exact h

/-- When the physical input is in L¹, the averaged output of the
preceding theorem is the transform of the averaged packet. -/
theorem family_output_eq (ν : Measure Y) [IsFiniteMeasure ν]
    {C N : ℝ} (hN : 0 < N)
    {b : Y → ℝ} {a y : Y → E}
    (hb : Continuous b) (ha : Continuous a) (hy : Continuous y)
    (hmax : ∀ t x, tangent C (b t) (a t) (y t) x ≤ 0)
    {F : E → ℂ} (hi : Integrable (synthesis F)) (ξ : E) :
    (∫ t, output N C (b t) (a t) (y t) F ξ ∂ν) =
    analysis (fun x => (∫ t, weight N C (b t) (a t) (y t) x ∂ν) * synthesis F x) ξ := by
  let G := fun t x => phase ξ x * (weight N C (b t) (a t) (y t) x * synthesis F x)
  have hg : Integrable (Function.uncurry G) (ν.prod volume) := by
    have hc : Continuous (fun p : Y × E =>
        phase ξ p.2 * weight N C (b p.1) (a p.1) (y p.1) p.2) := by
      unfold phase weight tangent
      fun_prop
    have hi' := (integrable_const (μ := ν) (1 : ℂ)).mul_prod hi
    have hm := hc.aestronglyMeasurable.mul hi'.aestronglyMeasurable
    have he : Function.uncurry G = fun p : Y × E =>
        phase ξ p.2 * weight N C (b p.1) (a p.1) (y p.1) p.2 * (1 * synthesis F p.2) := by
      funext p
      simp [G, Function.uncurry, mul_assoc]
    rw [he]
    apply hi'.mono hm
    refine Eventually.of_forall fun ⟨t,x⟩ => ?_
    dsimp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, phase_norm, one_mul, weight, Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hN.le (hmax t x)))
  refine Eq.trans (integral_integral_swap hg) ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [G, integral_const_mul, integral_mul_const]

end CentreIntegral



end
end OnePatch.Packets
