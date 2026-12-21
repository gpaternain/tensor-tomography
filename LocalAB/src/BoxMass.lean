import Boxes
import Mathlib.MeasureTheory.Integral.Prod

/-!
From one enlarged real norm to the exponentially small scaled collar
integral. The first complex parameter translates the U coordinate and
creates β. Both translations are literal formulas here. The collar is
integrated in the original product measure times h^(-dim V).
-/
namespace OnePatch.BoxMass
open Set Metric MeasureTheory Real Filter Boxes
noncomputable section

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {q c δ h d C K L A M R : ℝ}

/-- The translation used before introducing the auxiliary Gaussian. -/
def line (F : Phase V → H) (u : V) (z : ℂ) (x : Coord V) :=
  F (x + shift 0 (z.re • u), z.im • u)

/-- Joint continuity and the ordinary complex derivative along the
specified line on a neighbourhood of the closed parameter disc. -/
def regular (F : Phase V → H) (c : ℝ) : Prop :=
  ∀ u : V, ‖u‖ ≤ 1 → ∃ (U : Set ℂ) (G : ℂ × ↥(closedQ V (3*c)) → H),
    IsOpen U ∧ closedBall 0 c ⊆ U ∧
    ContinuousOn (fun p : ℂ × ↥(closedQ V (3*c)) => line F u p.1 p.2.val) (U ×ˢ univ) ∧
    ContinuousOn G (U ×ˢ univ) ∧
    ∀ z ∈ U, ∀ x : closedQ V (3*c), HasDerivAt (fun l => line F u l x.val) (G (z,x)) z

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem direction (β : V) : ∃ u : V, ‖u‖ ≤ 1 ∧ ‖β‖ • u = β := by
  by_cases hb : β = 0
  · exact ⟨0,by simp,by simp [hb]⟩
  have hn := norm_ne_zero_iff.mpr hb
  refine ⟨‖β‖⁻¹ • β, ?_, smul_inv_smul₀ hn β⟩
  rw [norm_smul, norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]

variable (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

/-- Estimate on every closed slice, including β=0, directly from the
untranslated real integral and a pointwise complex cap. -/
theorem all_slices (hc : 0 < c) (hh : 0 < h) (hd : 0 ≤ d) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (F : Phase V → H) (hol : regular F c)
    (hf : IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ)
    (hr : (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (C*M)^2)
    (hK : K^2 * μ.real (closedQ V (3*c)) ≤ (C*M*exp (d/h))^2)
    (hcap : ∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
      ∀ x ∈ closedQ V (3*c), ‖line F u z x‖ ≤ K)
    (β : V) (hb : ‖β‖ ≤ c) :
    (∫ x in closedQ V (3*c), ‖F (x,β)‖^2 ∂μ) ≤ C^2*M^2 * exp ((6*d/c)*‖β‖/h) := by
  obtain ⟨u,hu,hβ⟩ := direction β
  obtain ⟨U,G,hU,hsub,hline,hG,hder⟩ := hol u hu
  let f : ℂ × ↥(closedQ V (3*c)) → H := fun p => line F u p.1 p.2.val
  let z₀ := (‖β‖:ℂ) * Complex.I
  have hn : ‖z₀‖ = ‖β‖ := by
    rw [show z₀ = _ from rfl,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  have hz : z₀ ∈ closedBall (0:ℂ) c := by rwa [mem_closedBall,dist_zero_right,hn]
  have hdif (z) (hzu : z ∈ U) (x) :
      HasDerivAt (fun v => Translate.pack f hline v x) (Translate.pack G hG z x) z := by
    rw [Translate.pack_apply hG hzu]
    apply (hder z hzu x).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hzu] with v hv
    exact Translate.pack_apply hline hv _
  have hcont : ContinuousOn (fun p : ℂ × ↥(closedQ V (3*c)) =>
      Translate.pack G hG p.1 p.2) (U ×ˢ univ) :=
    hG.congr (fun _ hp => Translate.pack_apply hG hp.1 _)
  have hre (y : ℝ) (hy : |y| ≤ c) (x : closedQ V (3*c)) :
      Translate.pack f hline y x = F (x.val + shift 0 (y • u),0) := by
    have hy' : (y : ℂ) ∈ U := hsub (by
      rwa [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs])
    rw [Translate.pack_apply hline hy']
    simp only [line,Complex.ofReal_re,Complex.ofReal_im,zero_smul]
  have hz₀ (x : closedQ V (3*c)) : Translate.pack f hline z₀ x = F (x.val,β) := by
    rw [Translate.pack_apply hline (hsub hz)]
    simp only [line,z₀,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,sub_zero,add_zero,zero_smul,hβ]
    rw [show shift (0:ℝ) (0:V) = 0 from rfl, add_zero]
  have hbig (z) (hz' : z ∈ closedBall (0:ℂ) c) (x : closedQ V (3*c)) :
      ‖Translate.pack f hline z x‖ ≤ K := by
    rw [Translate.pack_apply hline (hsub hz')]
    exact hcap u hu z hz' x.val x.property
  have hs := Boxes.slice μ hc le_rfl u hu (fun x => F (x,0)) hf hr (F := Translate.pack f hline)
    (G := Translate.pack G hG) hU hsub hh hd (mul_nonneg hC hM) hdif hcont hre hK hbig hz
  simp_rw [hz₀,hn,mul_pow,← mul_div_assoc] at hs
  rw [← integral_subtype_comap (compact_Q (3*c)).measurableSet (fun x => ‖F (x,β)‖^2)]
  exact hs

/-- Genuine scaled measure, also available as a Haar measure for the
subsequent translation of the real coordinates at fixed β. -/
def scaled (μ : Measure (Coord V)) (ν : Measure V) (h : ℝ) : Measure (Phase V) :=
  ENNReal.ofReal ((h^Module.finrank ℝ V)⁻¹) • μ.prod ν

theorem scaled_haar (hh : 0 < h) : (scaled μ ν h).IsAddHaarMeasure :=
  by
  letI : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  exact Measure.IsAddHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
theorem scaled_integral (hh : 0 < h) (s : Set (Phase V)) (f : Phase V → ℝ) :
    (∫ p in s, f p ∂scaled μ ν h) =
      (∫ p in s, f p ∂μ.prod ν)/h^Module.finrank ℝ V := by
  rw [scaled,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Penalty left after the holomorphic part has been included in F. -/
def penalty (q c L δ A : ℝ) (p : Phase V) :=
  exp (-(q*c^2)*L*(‖p.2‖/(δ*A))^2 - q*L*(energy p.1 - ‖p.2‖^2))

def weighted (q c L δ A : ℝ) (F : Phase V → H) (p : Phase V) : H :=
  (penalty q c L δ A p : ℂ) • F p

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] in
theorem weighted_norm (F : Phase V → H) (p : Phase V) :
    ‖weighted q c L δ A F p‖^2 =
      exp (-2*(q*c^2)*L*(‖p.2‖/(δ*A))^2 - 2*q*L*(energy p.1 - ‖p.2‖^2)) * ‖F p‖^2 := by
  rw [weighted,norm_smul,mul_pow,Complex.norm_real,penalty,
    Real.norm_of_nonneg (exp_pos _).le,sq (exp _),←exp_add]
  congr 2
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] in
theorem continuous_penalty (q c L δ A : ℝ) :
    Continuous (penalty (V := V) q c L δ A) := by
  unfold penalty energy
  fun_prop

theorem weighted_integrable (F : Phase V → H)
    (hf : ContinuousOn F (closedOmega V c (δ*A) 3)) :
    IntegrableOn (fun p => ‖weighted q c L δ A F p‖^2) (closedOmega V c (δ*A) 3)
      (μ.prod ν) := by
  letI : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  apply ContinuousOn.integrableOn_compact (compact_full _ _ _)
  exact (((Complex.continuous_ofReal.comp (continuous_penalty _ _ _ _ _)).continuousOn.smul
    hf).norm.pow 2)

omit [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure] [NormedSpace ℝ V] in
theorem penalized_slice (F : Phase V → H) (β : V) (s : Set (Phase V))
    {C₁ e : ℝ} (hq : 0 < q) (hL : 0 < L) (he : ∀ x, (x,β) ∈ s → e ≤ energy x)
    (hi : IntegrableOn (fun x => ‖F (x,β)‖^2) (closedQ V (3*c)) μ)
    (hs : (∫ x in closedQ V (3*c), ‖F (x,β)‖^2 ∂μ) ≤ C^2*M^2*exp (C₁*‖β‖/h)) :
    ‖∫ x in closedQ V (3*c), s.indicator (fun p => ‖weighted q c L δ A F p‖^2) (x,β) ∂μ‖ ≤
      C^2*M^2*exp (Collars.exponent C₁ q c δ h A L ‖β‖ e) := by
  let w (y : ℝ) := -2*(q*c^2)*L*(‖β‖/(δ*A))^2 - 2*q*L*(y - ‖β‖^2)
  have hn (x : Coord V) : 0 ≤ s.indicator (fun p => ‖weighted q c L δ A F p‖^2) (x,β) :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  rw [Real.norm_of_nonneg (integral_nonneg hn)]
  calc
    _ ≤ ∫ x in closedQ V (3*c), exp (w e) * ‖F (x,β)‖^2 ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall hn) (hi.const_mul _)
      refine Eventually.of_forall fun x => ?_
      by_cases hx : (x,β) ∈ s
      · simp only [Set.indicator_of_mem hx, weighted_norm]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [exp_le_exp]
        unfold w
        linarith only [mul_le_mul_of_nonneg_left (he x hx) (show 0 ≤ 2*q*L by positivity)]
      · simp only [Set.indicator_of_not_mem hx]
        positivity
    _ ≤ exp (w e) * (C^2 * M^2 * exp (C₁*‖β‖/h)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hs (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ← exp_add]
      unfold Collars.exponent w
      congr 2
      ring

omit [BorelSpace V] in
/-- Fubini with the ambient scaled measure and an arbitrary measurable
piece s of the large box. -/
theorem on_strip (hh : 0 < h) (s : Set (Phase V)) (hs : MeasurableSet s)
    (hsub : s ⊆ closedOmega V c (δ*A) 3)
    (g : Phase V → ℝ) (hi : IntegrableOn g (closedOmega V c (δ*A) 3) (μ.prod ν)) :
    (∫ p in s, g p ∂scaled μ ν h) =
     (∫ β in closedBall 0 (3*δ*A), ∫ x in closedQ V (3*c), s.indicator g (x,β) ∂μ ∂ν)
       / h^Module.finrank ℝ V := by
  have he := hi.indicator hs
  rw [scaled_integral μ ν hh]
  conv_lhs =>
    lhs
    rw [← Set.inter_eq_right.mpr hsub,← setIntegral_indicator hs]
  unfold closedOmega IntegrableOn at he
  unfold closedOmega
  rw [← Measure.prod_restrict] at he ⊢
  rw [integral_prod_symm _ he, mul_assoc (3:ℝ) δ A]

/-- The lower displacement valid on a β slice of the collar. -/
def min_energy (c δ A : ℝ) (β : V) : ℝ :=
  if 3*δ*A/4 ≤ ‖β‖ then 0 else (3*c/4)^2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedSpace ℝ V] in
theorem min_energy_lower (hc : 0 ≤ c) {x : Coord V} {β : V}
    (hx : (x,β) ∈ outer V c (δ*A)) : min_energy c δ A β ≤ energy x := by
  unfold min_energy
  split
  · exact energy_nonneg x
  · rename_i hn
    apply (outer_alternative hc hx).resolve_right
    rwa [← mul_assoc]

/-- Given a wide real bound and a pointwise exponential-type cap, the
squared norm of the explicitly weighted field is exponentially small
on the outer collar. This uses the same scaled measure on the whole
strip and the collar. No complex slice integral bounds are assumed. -/
theorem bounds (hq : 0 < q) (hc : 0 < c) (hδ : 0 < δ) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hwidth : 3*δ*R ≤ c)
    (choice : 3*(6*d/c)*δ + 18*q*δ^2*R^2 ≤ Collars.rate q c) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M K : ℝ}, 0 < h → A = h*L → A ≤ R → 0 ≤ M →
      ∀ F : Phase V → H, regular F c → ContinuousOn F (closedOmega V c (δ*A) 3) →
        IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ →
        (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (C*M)^2 →
        K^2 * μ.real (closedQ V (3*c)) ≤ (C*M*exp (d/h))^2 →
        (∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
          ∀ x ∈ closedQ V (3*c), ‖line F u z x‖ ≤ K) →
        (∫ p in omega V c (δ*A) 3, ‖weighted q c L δ A F p‖^2 ∂scaled μ ν h) ≤
          (M*exp (Collars.rate q c*L))^2 ∧
        (∫ p in outer V c (δ*A), ‖weighted q c L δ A F p‖^2 ∂scaled μ ν h) ≤
          (M*exp (-6*Collars.rate q c*L))^2 := by
  filter_upwards [Collars.strips ν hq hc hδ (by positivity : 0 ≤ 6*d/c) (sq_nonneg C) choice,
    eventually_gt_atTop 0] with L hs hL
  intro h A M K hh hA hR hM F hol hF hf hr hK hcap
  have hinc : omega V c (δ*A) 3 ⊆ closedOmega V c (δ*A) 3 :=
    Set.prod_mono ball_subset_closedBall ball_subset_closedBall
  have hot : outer V c (δ*A) ⊆ closedOmega V c (δ*A) 3 := fun _ hx => hinc hx.1
  have hm (j : ℝ) : MeasurableSet (omega V c (δ*A) j) :=
    (isOpen_ball.prod isOpen_ball).measurableSet
  have hmo : MeasurableSet (outer V c (δ*A)) := (hm _).diff (hm _)
  let g : Phase V → ℝ := fun p => ‖weighted q c L δ A F p‖^2
  have hi : IntegrableOn g (closedOmega V c (δ*A) 3) (μ.prod ν) :=
    weighted_integrable μ ν F hF
  let part (s : Set (Phase V)) (β : V) := ∫ x in closedQ V (3*c), s.indicator g (x,β) ∂μ
  have hp (s : Set (Phase V)) (β : V) (hβ : β ∈ closedBall (0:V) (3*δ*A))
      (e : ℝ) (he : ∀ x, (x,β) ∈ s → e ≤ energy x) :
      ‖part s β‖ ≤ C^2*M^2 * exp (Collars.exponent (6*d/c) q c δ h A L ‖β‖ e) := by
    have hsβ : β ∈ closedBall (0:V) (3*(δ*A)) := by rwa [← mul_assoc]
    have hsmall : ‖β‖ ≤ c := by
      rw [mem_closedBall,dist_zero_right] at hβ
      exact (hβ.trans (mul_le_mul_of_nonneg_left hR (by positivity))).trans hwidth
    have hcont : ContinuousOn (fun x => F (x,β)) (closedQ V (3*c)) :=
      hF.comp (Continuous.prodMk_left β).continuousOn (fun _ hx => ⟨hx,hsβ⟩)
    exact penalized_slice μ F β s hq hL he
      ((hcont.norm.pow 2).integrableOn_compact (compact_Q _))
      (all_slices μ hc hh hd hC hM F hol hf hr hK hcap β hsmall)
  constructor
  · rw [on_strip μ ν hh _ (hm _) hinc g hi]
    exact (hs hh hA hR (part (omega V c (δ*A) 3)) (fun _ => 0)
      (fun β hβ => ⟨le_rfl,hp _ β hβ 0 (fun x _ => energy_nonneg x)⟩)).1
  · rw [on_strip μ ν hh _ hmo hot g hi]
    refine (hs hh hA hR (part (outer V c (δ*A))) (min_energy c δ A)
      (fun β hβ => ⟨?_,hp _ β hβ _ (fun _ hx => min_energy_lower hc.le hx)⟩)).2 ?_
    · unfold min_energy
      split <;> positivity
    · intro β _
      unfold min_energy
      split
      · exact Or.inr (by assumption)
      · exact Or.inl le_rfl

/-- The uniform real integral needed by the second translation. A fixed
coefficient loss on the collar is absorbed without any condition on h
beyond the relation to A. The comparison is pointwise before integration. -/
theorem collar_input (hq : 0 < q) (hc : 0 < c) (hδ : 0 < δ) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hwidth : 3*δ*R ≤ c) (J : ℝ) (hJ : 0 ≤ J)
    (choice : 3*(6*d/c)*δ + 18*q*δ^2*R^2 ≤ Collars.rate q c) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M K : ℝ}, 0 < h → A = h*L → A ≤ R → 0 ≤ M →
      ∀ F : Phase V → H, regular F c → ContinuousOn F (closedOmega V c (δ*A) 3) →
        IntegrableOn (fun x => ‖F (x,0)‖^2) (Q V (6*c)) μ →
        (∫ x in Q V (6*c), ‖F (x,0)‖^2 ∂μ) ≤ (C*M)^2 →
        K^2 * μ.real (closedQ V (3*c)) ≤ (C*M*exp (d/h))^2 →
        (∀ u : V, ‖u‖ ≤ 1 → ∀ z ∈ closedBall (0:ℂ) c,
          ∀ x ∈ closedQ V (3*c), ‖line F u z x‖ ≤ K) →
        ∀ v : Phase V → ℂ, (∀ p ∈ outer V c (δ*A), ‖v p‖ ≤ J * ‖weighted q c L δ A F p‖) →
        (∫ p in outer V c (δ*A), ‖v p‖^2 ∂scaled μ ν h) ≤
          (M*exp (-5*Collars.rate q c*L))^2 := by
  have hneg : -6*Collars.rate q c < -5*Collars.rate q c := by
    linarith only [Collars.rate_pos hq hc]
  filter_upwards [bounds (H := H) μ ν hq hc hδ hd hC hwidth choice,Collars.margin hneg J]
    with L hbst hmar
  intro h A M K hh hA hR hM F hol hF hf hr hK hcap v hv
  letI := scaled_haar μ ν hh
  have hot : outer V c (δ*A) ⊆ closedOmega V c (δ*A) 3 := fun _ hx =>
    ⟨ball_subset_closedBall hx.1.1,ball_subset_closedBall hx.1.2⟩
  have hm (j : ℝ) : MeasurableSet (omega V c (δ*A) j) :=
    (isOpen_ball.prod isOpen_ball).measurableSet
  have hmo : MeasurableSet (outer V c (δ*A)) := (hm _).diff (hm _)
  have hw : ContinuousOn (weighted q c L δ A F) (closedOmega V c (δ*A) 3) :=
    (Complex.continuous_ofReal.comp (continuous_penalty _ _ _ _ _)).continuousOn.smul hF
  have hi : IntegrableOn (fun p => ‖weighted q c L δ A F p‖^2)
      (outer V c (δ*A)) (scaled μ ν h) :=
    ((hw.norm.pow 2).integrableOn_compact (compact_full _ _ _)).mono_set hot
  calc
    _ ≤ ∫ p in outer V c (δ*A), J^2 * ‖weighted q c L δ A F p‖^2 ∂scaled μ ν h := by
      apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
        (hi.const_mul _)
      filter_upwards [ae_restrict_mem hmo] with p hp
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hv _ hp) 2
    _ ≤ J^2 * (M*exp (-6*Collars.rate q c*L))^2 := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbst hh hA hR hM F hol hF hf hr hK hcap).2 (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_pow,mul_left_comm]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmar hM) 2

omit [BorelSpace V] in
/-- Volume bound for use on the coarse complex discs of the second
translation. The constant has no dependence on h, δ or A. -/
theorem collar_volume [MeasurableAdd (Coord V)] [MeasurableAdd V] (hc : 0 ≤ c) (hh : 0 < h) (hδ : δ*A ≤ c) :
    (scaled μ ν h).real (collar V c (δ*A)) ≤
      (μ.prod ν).real (closedOmega V c c 3)*(1/h)^Module.finrank ℝ V := by
  letI : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure μ ν
  have hs : collar V c (δ*A) ⊆ closedOmega V c c 3 := by
    intro x hx
    refine ⟨closedBall_subset_closedBall ?_ hx.1.1,
      closedBall_subset_closedBall ?_ hx.1.2⟩
    · linarith only [hc]
    · linarith only [hc,hδ]
  have hv := measureReal_mono (μ := μ.prod ν) hs (compact_full c c 3).measure_lt_top.ne
  rw [scaled,Measure.real_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_comm,one_div,inv_pow]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end
end OnePatch.BoxMass
