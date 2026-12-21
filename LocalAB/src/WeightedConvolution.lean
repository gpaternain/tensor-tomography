import WeightRatios
import Leakage

/-! Uniform L² bound for the conjugated convolution operator in §3.
The Fourier kernel is the transform of the nonconstant part of a
coefficient, with any Fourier normalization included in the kernel. -/
namespace OnePatch.Angular
open Real Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E H : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E}
    [SFinite μ] [Measure.IsAddRightInvariant μ]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedSpace ℂ H]

omit [NormedSpace ℂ H] [NormedSpace ℝ H] in
private theorem slices {k u : E → ℝ} (hk : Integrable k μ) (hkm : Measurable k)
    (hk₀ : ∀ y, 0 ≤ k y) (hu : Measurable u)
    (hu₂ : Integrable (fun z => u z ^ 2) μ)
    (f : E → E → H) (hm : StronglyMeasurable (Function.uncurry f))
    (hf : ∀ x y, ‖f x y‖ ≤ k y * u (x-y)) :
    ∀ᵐ x ∂μ, Integrable (f x) μ := by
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
  filter_upwards [hg.prod_right_ae] with x hx
  apply (hk.add hx).mono' (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  refine Eventually.of_forall fun y => (hf x y).trans ?_
  change _ ≤ k y + k y * u (x-y) ^ 2
  rw [← mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u (x-y)-1/2)]) (hk₀ _)

variable {s t κ : ℝ} (N : ℕ) (b j : ℝ)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem slopeWeight_pos (hs : 1 ≤ s) (hk : 0 ≤ κ) (x : E) :
    0 < slopeWeight N κ s t b j x := by
  have hm : 0 < M N κ (slopeB s t x) :=
    lt_of_lt_of_le (by norm_num) (M_bounds N hk (slopeB_pos hs t x)).1
  exact mul_pos (rpow_pos_of_pos hm _) (rpow_pos_of_pos (lambda_pos hs _) _)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem slopeWeight_continuous (hs : 1 ≤ s) (hk : 0 ≤ κ) :
    Continuous (slopeWeight N κ s t b j : E → ℝ) := by
  have hm (x : E) : 0 < M N κ (slopeB s t x) :=
    lt_of_lt_of_le (by norm_num) (M_bounds N hk (slopeB_pos hs t x)).1
  have hc : Continuous (fun x : E => M N κ (slopeB s t x)) := by
    unfold M
    refine continuous_const.add (continuous_const.div ?_ ?_)
    · unfold slopeB; fun_prop
    · exact fun x => (add_pos_of_pos_of_nonneg (slopeB_pos hs t x) hk).ne'
  have hl : Continuous (lambda s : E → ℝ) := by unfold lambda; fun_prop
  exact (hc.rpow_const (fun x => Or.inl (hm x).ne')).mul
    (hl.rpow_const (fun x => Or.inl (lambda_pos hs x).ne'))

def momentKernel (b j : ℝ) (K : E → ℂ) (y : E) :=
  (1 + ‖y‖) ^ (2 * |b| + |j|) * ‖K y‖

def conjugateKernel (w : E → ℝ) (K : E → ℂ) (F : E → H) (x y : E) :=
  (w x / w (x-y)) • (K y • F (x-y))

/-- The kernel with input and output weights is Bochner integrable for
almost every output frequency. Its integral has the stated L² bound. -/
theorem conjugate_L2 (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {K : E → ℂ} (hK : StronglyMeasurable K) (hi : Integrable (momentKernel b j K) μ)
    {F : E → H} (hF : StronglyMeasurable F) (h₂ : Integrable (fun z => ‖F z‖ ^ 2) μ) :
    let G := conjugateKernel (slopeWeight N κ s t b j) K F
    (∀ᵐ x ∂μ, Integrable (G x) μ) ∧
    Integrable (fun x => ‖∫ y, G x y ∂μ‖ ^ 2) μ ∧
    (∫ x, ‖∫ y, G x y ∂μ‖ ^ 2 ∂μ) ≤
      ((2 * exp (1/16)) ^ |b| * ∫ y, momentKernel b j K y ∂μ) ^ 2 *
        ∫ z, ‖F z‖ ^ 2 ∂μ := by
  let C := (2 * exp (1/16)) ^ |b|
  let w : E → ℝ := slopeWeight N κ s t b j
  let G := conjugateKernel w K F
  have hw : Measurable w := (slopeWeight_continuous N b j hs hk).measurable
  have hp : ∀ x, 0 < w x := slopeWeight_pos N b j hs hk
  have hG : StronglyMeasurable (Function.uncurry G) :=
    ((hw.comp measurable_fst).div (hw.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.smul
      ((hK.comp_measurable measurable_snd).smul
        (hF.comp_measurable (measurable_fst.sub measurable_snd)))
  have hkm : Measurable (fun y => C * momentKernel b j K y) :=
    measurable_const.mul ((((continuous_const.add continuous_norm).rpow_const
      (fun _ => Or.inr (by positivity))).measurable).mul hK.norm.measurable)
  have hk₀ : ∀ y, 0 ≤ C * momentKernel b j K y := by
    intro y; unfold C momentKernel; positivity
  have hbound (x y : E) : ‖G x y‖ ≤ C * momentKernel b j K y * ‖F (x-y)‖ := by
    unfold G conjugateKernel
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (hp _) (hp _)),norm_smul]
    have hr := slopeWeight_ratio hs ht hk N b j x (x-y)
    rw [sub_sub_cancel] at hr
    refine (mul_le_mul_of_nonneg_right hr (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ?_
    unfold C momentKernel
    exact le_of_eq (by ring)
  have h := Leakage.young (hi.const_mul C) hkm hk₀ hF.norm.measurable (fun _ => norm_nonneg _)
    h₂ G hG hbound
  rw [integral_const_mul] at h
  exact ⟨slices (hi.const_mul C) hkm hk₀ hF.norm.measurable h₂ G hG hbound,h⟩

/-- Equivalent weighted formulation with the ordinary convolution
inside the norm. No integrability of the output is assumed. -/
theorem weighted_convolution_L2 [SMulCommClass ℂ ℝ H]
    (hs : 1 ≤ s) (ht : |t| ≤ 1/4) (hk : 0 ≤ κ)
    {K : E → ℂ} (hK : StronglyMeasurable K) (hi : Integrable (momentKernel b j K) μ)
    {F : E → H} (hF : StronglyMeasurable F)
    (h₂ : Integrable (fun z => ‖slopeWeight N κ s t b j z • F z‖ ^ 2) μ) :
    let w : E → ℝ := slopeWeight N κ s t b j
    (∀ᵐ x ∂μ, Integrable (fun y => K y • F (x-y)) μ) ∧
    Integrable (fun x => ‖w x • ∫ y, K y • F (x-y) ∂μ‖ ^ 2) μ ∧
    (∫ x, ‖w x • ∫ y, K y • F (x-y) ∂μ‖ ^ 2 ∂μ) ≤
      ((2 * exp (1/16)) ^ |b| * ∫ y, momentKernel b j K y ∂μ) ^ 2 *
        ∫ z, ‖w z • F z‖ ^ 2 ∂μ := by
  let w : E → ℝ := slopeWeight N κ s t b j
  have hw : Measurable w := (slopeWeight_continuous N b j hs hk).measurable
  have hp : ∀ x, 0 < w x := slopeWeight_pos N b j hs hk
  have h := conjugate_L2 N b j hs ht hk hK hi (hw.stronglyMeasurable.smul hF) h₂
  have he : conjugateKernel w K (fun z => w z • F z) =
      fun x y => w x • (K y • F (x-y)) := by
    funext x y
    unfold conjugateKernel
    rw [smul_comm (K y),smul_smul,div_mul_cancel₀ _ (hp _).ne']
  dsimp only at h ⊢
  unfold w at he
  rw [he] at h
  refine ⟨?_,?_⟩
  · filter_upwards [h.1] with x hx
    have h' := hx.smul (w x)⁻¹
    change Integrable (fun y => (w x)⁻¹ • (w x • (K y • F (x-y)))) μ at h'
    simpa only [inv_smul_smul₀ (hp x).ne'] using h'
  · have h' := h.2
    simp_rw [integral_smul] at h'
    exact h'

end
end OnePatch.Angular
