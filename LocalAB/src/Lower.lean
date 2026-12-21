import Core
import Translate
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
A lower bound independent of the collar estimate. Work solely on the
real core times an imaginary ball of radius αh, where χ is identically
one. There the graph of the differentiated weighted cutoff controls
the holomorphic three-component tuple by a pointwise triangular map.
The only volume factor is the positive measure of the unit ball times α^ℓ.
-/
namespace OnePatch.Lower
open Set Metric MeasureTheory Filter Real
noncomputable section

variable {q c h A L δ M C B K : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The vector E packages all the differentiated entries. In the
application E itself is the Hilbert sum of the Y and scaled Z blocks. -/
abbrev Tuple (E : Type*) := WithLp 2 (ℂ × E)

def triple {Z : Type*} (f y : ℂ) (z : Z) : Tuple (WithLp 2 (ℂ × Z)) :=
  (WithLp.equiv 2 _).symm (f, (WithLp.equiv 2 _).symm (y, z))

/-- Remove the logarithmic derivative of the multiplier.
Here a is iA(φ_Y,δφ_Z). -/
def remove (u : Tuple E) (a : E) : Tuple E :=
  (WithLp.equiv 2 _).symm (u.fst, u.snd - u.fst • a)

theorem remove_bound (u : Tuple E) (a : E) (ha : ‖a‖ ≤ K) :
    ‖remove u a‖ ^ 2 ≤ (2 + 2*K^2) * ‖u‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖u.fst‖^2 + ‖u.snd - u.fst • a‖^2 ≤
    (2 + 2*K^2) * (‖u.fst‖^2 + ‖u.snd‖^2)
  have hd := norm_sub_le u.snd (u.fst • a)
  rw [norm_smul] at hd
  have hb := hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  nlinarith only [hsq,sq_nonneg (‖u.snd‖ - ‖u.fst‖*K), sq_nonneg ‖u.fst‖,
    sq_nonneg (K*‖u.snd‖)]

/-- The genuine product rule at a point of the core. One real
coordinate at a time suffices for both Y and Z. -/
theorem product {χ φ : ℝ → ℝ} {k : ℝ → ℂ} {g : ℝ} {p : ℂ}
    (hχ : χ =ᶠ[nhds 0] fun _ => 1) (hφ : HasDerivAt φ g 0)
    (hk : HasDerivAt k p 0) (hA : A = h*L) :
    (-Complex.I * (h:ℂ)) *
      deriv (fun t : ℝ => ((χ t * exp (-L * φ t) : ℝ) : ℂ) * k t) 0 =
    (exp (-L * φ 0) : ℂ) * ((-Complex.I * (h:ℂ)) * p) +
      ((exp (-L * φ 0) : ℂ) * k 0) * (Complex.I * A * g) := by
  have he : (fun t : ℝ => ((χ t * exp (-L * φ t) : ℝ) : ℂ) * k t) =ᶠ[nhds 0]
      (fun t : ℝ => (exp (-L * φ t) : ℂ) * k t) := by
    filter_upwards [hχ] with t ht
    rw [ht,one_mul]
  rw [he.deriv_eq, (((hφ.const_mul (-L)).exp.ofReal_comp).mul hk).deriv, hA]
  push_cast
  ring

def penalty (q c L δ A b e : ℝ) : ℝ :=
  exp (-(q*c^2)*L*(b/(δ*A))^2 - q*L*(e-b^2))

/-- Relation of the complex weight to the real cutoff multiplier,
including the sign of the imaginary slope correction. -/
theorem phase (t : ℂ) (u : Tuple E) (b e : ℝ) :
    penalty q c L δ A b e * ‖Complex.exp (-(L:ℂ)*t) • u‖ =
    ‖(exp (-L * (t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2)) : ℂ) • u‖ := by
  rw [norm_smul, norm_smul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (exp_pos _).le, ← mul_assoc]
  unfold penalty
  rw [← exp_add,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring_nf

/-- Pointwise input on the real core. The correction vector a is
the logarithmic derivative in the product rule. We allow its norm
to be bounded without any smallness assumption. -/
def Match (q c L δ A b K : ℝ) (H u : Tuple E) : Prop :=
  ∃ (e : ℝ) (t : ℂ) (k : Tuple E) (a : E), e ≤ 5*(c/100)^2 ∧ ‖a‖ ≤ K ∧
    H = Complex.exp (-(L:ℂ)*t) • k ∧
    u.fst = (exp (-L * (t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2)) : ℂ) * k.fst ∧
    u.snd = (exp (-L * (t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2)) : ℂ) • k.snd +
      u.fst • a

theorem pointwise {b : ℝ} {H u : Tuple E}
    (hq : 0 < q) (hL : 0 < L)
    (gauss : exp (-1) ≤ exp (-(q*c^2)*L*(b/(δ*A))^2))
    (hm : Match q c L δ A b K H u) :
    (exp (-1) * exp (-(Collars.rate q c / 2)*L))^2 * ‖H‖^2 ≤
       (2 + 2*K^2)*‖u‖^2 := by
  obtain ⟨e,t,k,a,he,ha,rfl,h₀,h₁⟩ := hm
  have hw : exp (-1) * exp (-(Collars.rate q c / 2)*L) ≤ penalty q c L δ A b e := by
    unfold penalty
    rw [sub_eq_add_neg (_*L*_), exp_add]
    apply mul_le_mul gauss _ (exp_pos _).le (exp_pos _).le
    rw [exp_le_exp]
    have hsmall : e-b^2 ≤ c^2/40 := by nlinarith [sq_nonneg c,sq_nonneg b]
    unfold Collars.rate
    nlinarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ q*L by positivity)]
  have hremove : remove u a =
      (exp (-L * (t.re + q*(e-b^2) + q*c^2*(b/(δ*A))^2)) : ℂ) • k := by
    apply (WithLp.equiv 2 (ℂ × E)).injective
    apply Prod.ext
    · exact h₀
    · simp only [remove,WithLp.equiv_snd,WithLp.equiv_symm_snd,WithLp.smul_snd,h₁,add_sub_cancel_right]
  rw [← mul_pow]
  apply le_trans _ (remove_bound u a ha)
  apply pow_le_pow_left₀ (by positivity)
  rw [hremove, ← phase]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

/- Each selected core (a fixed compact subtype) has its unscaled measure.
No translation variables are dropped from the integrals. -/
section Slice
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {S : Set X}

theorem slice {H : S → Tuple E} {u : X → Tuple E} {b : ℝ}
    (hq : 0 < q) (hL : 0 < L) (hs : MeasurableSet S)
    (gauss : exp (-1) ≤ exp (-(q*c^2)*L*(b/(δ*A))^2))
    (hi : Integrable (fun x => ‖u x‖^2) ν)
    (hm : ∀ x : S, Match q c L δ A b K (H x) (u x))
    (ht : (M/4)^2 ≤ ∫ x : S, ‖H x‖^2 ∂ν.comap Subtype.val) :
    (exp (-1) * exp (-(Collars.rate q c/2)*L) * (M/4))^2 ≤
      (2+2*K^2)*(∫ x, ‖u x‖^2 ∂ν) := by
  have hsi : Integrable (fun x : S => ‖u x‖^2) (ν.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hs).mp hi.integrableOn
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans
  rw [← integral_const_mul]
  apply le_trans (b := ∫ x : S, (2+2*K^2)*‖u x‖^2 ∂ν.comap Subtype.val)
  · exact integral_mono_of_nonneg (Eventually.of_forall fun x => by
      change 0 ≤ _^2 * ‖H x‖^2; positivity) (hsi.const_mul _) (Eventually.of_forall
        fun x => pointwise hq hL gauss (hm x))
  · rw [integral_const_mul, integral_subtype_comap hs (fun x => ‖u x‖^2)]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)) (by positivity)
end Slice

section Integrate
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [Measure.IsAddHaarMeasure μ]
  {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν] {S : Set X}

theorem integrate {α : ℝ} {H : V → S → Tuple E} {u : X × V → Tuple E}
    (hq : 0 < q) (hL : 0 < L) (hh : 0 < h) (hα : 0 < α) (hs : MeasurableSet S)
    (gauss : ∀ β : V, ‖β‖ ≤ α*h → exp (-1) ≤ exp (-(q*c^2)*L*(‖β‖/(δ*A))^2))
    (hi : Integrable (fun p => ‖u p‖^2) (ν.prod μ))
    (hm : ∀ β : V, ‖β‖ ≤ α*h → ∀ x : S, Match q c L δ A ‖β‖ K (H β x) (u (x,β)))
    (ht : ∀ β : V, ‖β‖ ≤ α*h → (M/4)^2 ≤ ∫ x : S, ‖H β x‖^2 ∂ν.comap Subtype.val) :
    μ.real (closedBall 0 1) * α^Module.finrank ℝ V *
      (exp (-1) * exp (-(Collars.rate q c/2)*L) * (M/4))^2 ≤
      (2+2*K^2) * ((∫ p, ‖u p‖^2 ∂ν.prod μ) / h^Module.finrank ℝ V) := by
  let B := closedBall (0:V) (α*h)
  let D := exp (-1) * exp (-(Collars.rate q c/2)*L) * (M/4)
  let f (β : V) := (2+2*K^2) * (∫ x, ‖u (x,β)‖^2 ∂ν)
  have hf : Integrable f μ := hi.integral_prod_right.const_mul _
  have h₁ : (∫ _ in B, D^2 ∂μ) ≤ ∫ β in B, f β ∂μ := by
    refine setIntegral_mono_on_ae (integrableOn_const.mpr (Or.inr measure_closedBall_lt_top))
      hf.integrableOn measurableSet_closedBall ?_
    filter_upwards [hi.prod_left_ae] with β hβ
    intro hβ'
    have hβ₁ : ‖β‖ ≤ α*h := by simpa only [B,mem_closedBall,dist_zero_right] using hβ'
    exact slice hq hL hs (gauss β hβ₁) hβ (hm β hβ₁) (ht β hβ₁)
  have h₂ : ∀ β, 0 ≤ f β := fun β =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have he := h₁.trans (setIntegral_le_integral hf (Eventually.of_forall h₂))
  rw [setIntegral_const,smul_eq_mul] at he
  unfold B f at he
  rw [Measure.addHaar_real_closedBall' μ _ (by positivity),mul_pow,integral_const_mul] at he
  rw [integral_prod_symm _ hi, ← mul_div_assoc (2 + 2*K^2),le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by unfold D; ring)) he

end Integrate

section Normalize

/-- Absorb the fixed slope volume, multiplier, and core constants at a
threshold which is independent of h, A and M. -/
theorem absorb {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {M N : ℝ}, 0 < M → 0 ≤ N →
      d * (exp (-1) * exp (-(a/2)*L) * (M/4))^2 ≤ (2 + 2*K^2)*N^2 →
        0 < N ∧ M * exp (-a*L) ≤ N := by
  let D := d * exp (-1)^2 / 16
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < 2+2*K^2 := by positivity
  filter_upwards [Collars.margin (show -a < 0 by linarith) ((2+2*K^2)/D)] with L he
  rw [zero_mul,exp_zero,div_mul_eq_mul_div,div_le_iff₀ hD,one_mul] at he
  intro M N hM hN hi
  have hsq : exp (-(a/2)*L)^2 = exp (-a*L) := by
    rw [sq,← exp_add]
    congr 1
    ring
  have hu : M * exp (-a*L) ≤ N := by
    apply (sq_le_sq₀ (by positivity) hN).mp
    apply le_of_mul_le_mul_left _ hK
    apply le_trans _ hi
    rw [mul_pow, mul_pow (exp (-1) * _),mul_pow (exp (-1)), hsq]
    have hm := mul_le_mul_of_nonneg_right he
      (show 0 ≤ M^2 * exp (-a*L) by positivity)
    unfold D at hm
    linarith only [hm]
  exact ⟨lt_of_lt_of_le (by positivity) hu,hu⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [Measure.IsAddHaarMeasure μ]
  {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {ν : Measure X} [SFinite ν] {S : Set X} [CompactSpace S]
  [IsFiniteMeasure (ν.comap (Subtype.val : S → X))]
  [SecondCountableTopologyEither S (Tuple E)]

/-- For each β of norm ≤ h, the input on the real core is translated
along the associated complex direction. Only pointwise first complex
derivatives and the two undifferentiated integral bounds are required.
The derivative may depend on β without any continuity in β. -/
def Line (ν : Measure X) (c C B h M : ℝ) (β : V) (H : S → Tuple E) : Prop :=
  ∃ (U : Set ℂ) (f g : ℂ → C(S,Tuple E)),
    IsOpen U ∧ closedBall 0 c ⊆ U ∧
    (∀ z ∈ U, ∀ x, HasDerivAt (fun t => f t x) (g z x) z) ∧
    ContinuousOn (fun p : ℂ × S => g p.1 p.2) (U ×ˢ univ) ∧
    (∀ z ∈ closedBall (0:ℂ) c, z.im = 0 →
      (∫ x : S, ‖f z x‖^2 ∂ν.comap Subtype.val) ≤ (B*M)^2) ∧
    (∀ z ∈ closedBall (0:ℂ) c,
      (∫ x : S, ‖f z x‖^2 ∂ν.comap Subtype.val) ≤ (B*M*exp (C/h))^2) ∧
    (M/2)^2 ≤ (∫ x : S, ‖f 0 x‖^2 ∂ν.comap Subtype.val) ∧
    (∀ x : S, f (Complex.I * (‖β‖:ℂ)) x = H x)

include μ in
theorem normalized (hq : 0 < q) (hc : 0 < c) (hd : 0 < δ)
    (hC : 0 ≤ C) (hB : 0 < B) (hs : MeasurableSet S) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h A M N : ℝ}, 0 < h → h ≤ c → A = h*L → 0 < M → 0 ≤ N →
      ∀ (H : V → S → Tuple E) (u : X × V → Tuple E),
      (∀ β : V, ‖β‖ ≤ h → Line ν c C B h M β (H β)) →
      (∀ β : V, ‖β‖ < δ*A → ∀ x : S, Match q c L δ A ‖β‖ K (H β x) (u (x,β))) →
      Integrable (fun p => ‖u p‖^2) (ν.prod μ) →
      ((∫ p, ‖u p‖^2 ∂ν.prod μ) / h^Module.finrank ℝ V) ≤ N^2 →
        0 < N ∧ M * exp (-Collars.rate q c * L) ≤ N := by
  let ν₀ : Measure S := ν.comap Subtype.val
  obtain ⟨α,hα,hα',hper⟩ :=
    Core.radius (H := Lp (Tuple E) 2 ν₀) hc hC hB
  have hvol : 0 < μ.real (closedBall (0:V) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne' measure_closedBall_lt_top.ne
  have hfixed := mul_pos hvol (pow_pos hα (Module.finrank ℝ V))
  filter_upwards [Collars.submean_gaussian hq hc hd, eventually_gt_atTop 0,
    absorb (Collars.rate_pos hq hc) hfixed K] with L hg hL hab
  intro h A M N hh hhc ha hM hN H u hl hm hi hu
  have hle := mul_le_of_le_one_left hh.le (show α ≤ 1 by linarith)
  have hlt : α*h < δ*A := lt_of_lt_of_le (mul_lt_of_lt_one_left hh (show α < 1 by linarith))
    (hg hh ha hh.le le_rfl).1
  apply hab hM hN
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2 + 2*K^2 by positivity))
  refine integrate hq hL hh hα hs (fun β hb =>
    (hg hh ha (norm_nonneg β) (hb.trans hle)).2) hi
    (H := H) (fun β hb => hm β (hb.trans_lt hlt)) ?_
  intro β hb
  obtain ⟨U,f,g,hU,hsub,hder,hct,hreal,hbig,hcore,heq⟩ := hl β (hb.trans hle)
  have hzero : M/2 ≤ ‖Translate.family ν₀ f 0‖ := by
    rw [← sq_le_sq₀ (by positivity : 0 ≤ M/2) (norm_nonneg _), Translate.norm_sq]
    exact hcore
  have hnorm : ‖Complex.I * (‖β‖:ℂ)‖ ≤ α*h := by
    rw [norm_mul,Complex.norm_I, one_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    exact hb
  have hres := hper hh hhc hM.le (Translate.family ν₀ f)
    ((Translate.differentiableOn ν₀ hU hder hct).mono hsub)
    (fun z hz hz' => (Translate.norm_le ν₀ f z (by positivity)).mpr (hreal z hz hz'))
    (fun z hz => (Translate.norm_le ν₀ f z (by positivity)).mpr (hbig z hz))
    hzero _ hnorm
  have hsquare := pow_le_pow_left₀ (by positivity : 0 ≤ M/4) hres 2
  rw [Translate.norm_sq] at hsquare
  simp only [heq] at hsquare
  exact hsquare

end Normalize

end
end OnePatch.Lower

