import MSBand

/-! An integrable, continuous majorant for the L² norms of the
angular-frequency slices. The same majorant has an integrable first moment. -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

section Profile
variable {D : Type*} [NormedAddCommGroup D]

private def sliceDecay (n : ℕ) (x : D) : ℝ := ((1 + ‖x‖)^n)⁻¹

private theorem sliceDecay_continuous (n : ℕ) : Continuous (sliceDecay (D := D) n) :=
  ((continuous_const.add continuous_norm).pow n).inv₀ (fun x => by positivity)

private theorem sliceDecay_nonneg (n : ℕ) (x : D) : 0 ≤ sliceDecay n x := by
  unfold sliceDecay
  positivity

private theorem sliceDecay_le_one (n : ℕ) (x : D) : sliceDecay n x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))

private theorem sliceDecay_integrable [MeasurableSpace D] (μ : Measure D) [μ.HasTemperateGrowth] :
    Integrable (sliceDecay μ.integrablePower) μ := by
  have h := SchwartzMap.integrable_pow_neg_integrablePower μ
  convert h using 1
  funext x
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  rfl

private theorem sliceDecay_moment [MeasurableSpace D] [BorelSpace D] (μ : Measure D)
    [μ.HasTemperateGrowth] :
    Integrable (sliceDecay (μ.integrablePower + 1)) μ ∧
    Integrable (fun x => ‖x‖ * sliceDecay (μ.integrablePower + 1) x) μ := by
  have h (x : D) : (1 + ‖x‖) * sliceDecay (μ.integrablePower + 1) x =
      sliceDecay μ.integrablePower x := by
    unfold sliceDecay
    rw [pow_succ,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  constructor
  · apply (sliceDecay_integrable μ).mono' (sliceDecay_continuous _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sliceDecay_nonneg _ _),← h]
    exact le_mul_of_one_le_left (sliceDecay_nonneg _ _) (le_add_of_nonneg_right (norm_nonneg _))
  · apply (sliceDecay_integrable μ).mono'
      (continuous_norm.mul (sliceDecay_continuous _)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sliceDecay_nonneg _ _)),← h]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sliceDecay_nonneg _ _)
end Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

private theorem schwartz_bound (v : Test E) (b : ℕ) :
    ∃ C : ℝ, ∀ z : Phase E, (1 + ‖z‖)^b * ‖rep v z‖ ≤ C := by
  refine ⟨2^b * (Finset.Iic (b,0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) (rep v), ?_⟩
  intro z
  simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (b,0)) (k := b) (n := 0) le_rfl le_rfl (rep v) z

private theorem separate_slice_decay (v : Test E) {p : ℕ} (e : (Fin p → ℝ) → E)
    (he : ∀ η, ‖η‖ ≤ ‖e η‖) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η (y : ℝ × E),
      ‖rep v (y.1,y.2,e η)‖ ≤ C * sliceDecay a η * sliceDecay b y := by
  obtain ⟨C,hC⟩ := schwartz_bound v (a+b)
  refine ⟨C, (show 0 ≤ (1 + ‖(0:Phase E)‖)^(a+b) * ‖rep v 0‖ by positivity).trans (hC 0), ?_⟩
  intro η y
  let z : Phase E := (y.1,y.2,e η)
  have hη : ‖η‖ ≤ ‖z‖ := (he η).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have hy : ‖y‖ ≤ ‖z‖ :=
    max_le (norm_fst_le z) ((norm_fst_le z.2).trans (norm_snd_le z))
  unfold sliceDecay
  rw [mul_assoc,← mul_inv,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  refine le_trans ?_ (hC z)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add_left hη 1) a)
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hy 1) b)
      (by positivity) (by positivity)) (norm_nonneg _)

variable [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]

/-- A single integrable first-moment bound works for all angular slices,
including exceptional frequencies with respect to the angular measure. -/
theorem slice_majorant (v : Test E) {p : ℕ} (e : (Fin p → ℝ) → E)
    (he : ∀ η, ‖η‖ ≤ ‖e η‖) :
    ∃ M : (Fin p → ℝ) → ℝ, (∀ η, 0 ≤ M η) ∧ Continuous M ∧ Integrable M ∧
      Integrable (fun η => ‖η‖ * M η) ∧ ∀ η,
      Integrable (fun y : ℝ × E => ‖rep v (y.1,y.2,e η)‖^2) ∧
      (∫ y : ℝ × E, ‖rep v (y.1,y.2,e η)‖^2) ≤ (M η)^2 := by
  let a := (volume : Measure (Fin p → ℝ)).integrablePower + 1
  let b := (volume : Measure (ℝ × E)).integrablePower
  obtain ⟨C,hC,h⟩ := separate_slice_decay v e he a b
  let I := ∫ y : ℝ × E, sliceDecay b y
  have hI : 0 ≤ I := integral_nonneg (sliceDecay_nonneg _)
  let K := C * Real.sqrt I
  have hK : 0 ≤ K := mul_nonneg hC (Real.sqrt_nonneg _)
  obtain ⟨hm,hm'⟩ := sliceDecay_moment (volume : Measure (Fin p → ℝ))
  refine ⟨fun η => K * sliceDecay a η, fun η => mul_nonneg hK (sliceDecay_nonneg _ _),
    continuous_const.mul (sliceDecay_continuous _),hm.const_mul K,?_,?_⟩
  · convert hm'.const_mul K using 1
    funext η
    exact mul_left_comm _ _ _
  intro η
  let f := fun y : ℝ × E => ‖rep v (y.1,y.2,e η)‖^2
  have hc : Continuous f := by
    apply Continuous.pow
    exact ((rep v).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).norm
  have hi := (sliceDecay_integrable (volume : Measure (ℝ × E))).const_mul ((C * sliceDecay a η)^2)
  have hle : ∀ y, f y ≤ (C * sliceDecay a η)^2 * sliceDecay b y := by
    intro y
    apply (pow_le_pow_left₀ (norm_nonneg _) (h η y) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_right (sliceDecay_nonneg _ _) (sliceDecay_le_one _ _))
      (sq_nonneg _)
  have hf : Integrable f := by
    apply hi.mono' hc.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ f y from sq_nonneg _)]
    exact hle y
  refine ⟨hf,(integral_mono hf hi hle).trans_eq ?_⟩
  rw [integral_const_mul]
  change (C * sliceDecay a η)^2 * I = (C * Real.sqrt I * sliceDecay a η)^2
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hI]
  ring

/-- A common integrable bound in the base variables, independent of angular frequency. -/
theorem slice_uniform_bound (v : Test E) :
    ∃ B : (ℝ × E) → ℝ, Integrable B ∧ ∀ η : E, ∀ y : ℝ × E,
      ‖rep v (y.1,y.2,η)‖^2 ≤ B y := by
  let b := (volume : Measure (ℝ × E)).integrablePower
  obtain ⟨C,hC⟩ := schwartz_bound v b
  refine ⟨fun y => C^2 * sliceDecay b y,
    (sliceDecay_integrable (volume : Measure (ℝ × E))).const_mul _,?_⟩
  intro η y
  let z : Phase E := (y.1,y.2,η)
  have hy : ‖y‖ ≤ ‖z‖ :=
    max_le (norm_fst_le z) ((norm_fst_le z.2).trans (norm_snd_le z))
  have h : ‖rep v z‖ ≤ C * sliceDecay b y := by
    rw [sliceDecay,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add_left hy 1) b)
      (norm_nonneg _)).trans (hC z)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right (sliceDecay_nonneg _ _) (sliceDecay_le_one _ _))
    (sq_nonneg _)

end
end OnePatch.Angular.Calculus.Realization
