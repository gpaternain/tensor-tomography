import Reflected
import TestL2
import Boxes

/-!
L² windows for actual compactly supported smooth test functions.
The multiplier is kept fixed during translation. In particular its
derivatives never contribute to the jet identity. The zeroth order
identity on the real diameter suffices for every order.
-/
namespace OnePatch.Reflected
open Complex MeasureTheory Set Metric Filter Topology Concrete
open scoped ComplexConjugate
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω s t : Set X} {Q : Coef X} {u : Test μ Ω} {v : X}
  {r h d B K : ℝ} {U : Set ℂ} {f : ℂ × s → ℂ}

theorem local_norm (hs : IsCompact s) (hsu : Function.support Q.val ⊆ s) (w : Test μ Ω) :
    ‖mult μ Ω Q w‖^2 =
      ∫ x : s, ‖Q.val x.val * w.val x.val‖^2 ∂(μ.comap Subtype.val) := by
  rw [norm_integral,integral_subtype_comap hs.measurableSet
    (fun x => ‖Q.val x * w.val x‖^2)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have he : Q.val x = 0 := by
    by_contra hne
    exact hx (hsu hne)
  simp [he]

theorem identify_jet (hs : IsCompact s) (hsu : Function.support Q.val ⊆ s)
    (hu : IsOpen U) (hz : 0 ∈ U) (hf : Regular U f) (hh : 0 < h)
    (ht : ∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s,
      f (y,x) = Q.val x.val * u.val (x.val + y • v)) (j : ℕ) :
    letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
    letI := Boxes.subvolume μ hs
    ‖mult μ Ω Q ((Cutoff.D (coord μ Ω v) h ^ j) u)‖ =
      h^j * ‖iteratedDeriv j
        (Translate.family (μ.comap (Subtype.val : s → X)) (continuousFamily hf)) 0‖ := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI := Boxes.subvolume μ hs
  let w (i : ℕ) := (dt μ Ω v ^ i) u
  have hs' (i : ℕ) (y : X) :
      HasFDerivAt (w i).val (fderiv ℝ (w i).val y) y :=
    (diff_of_smooth (regular (w i)) y).hasFDerivAt
  have hd (i : ℕ) (y : X) : (w (i+1)).val y = fderiv ℝ (w i).val y v := by
    unfold w
    rw [pow_succ', Module.End.mul_apply]
    rfl
  have hj := l2_jet (μ.comap (Subtype.val : s → X)) hu hf
    (s := fun i => (w i).val) (base := Subtype.val) (b := fun x => Q.val x.val)
    hs' hd ht j hz
  have he := (local_norm hs hsu (w j)).trans hj.symm
  rw [Cutoff.D,smul_pow,LinearMap.smul_apply,map_smul,norm_smul,norm_pow,
    norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_of_nonneg hh.le]
  exact congrArg (fun a => h^j * a)
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he)

theorem integrable_squared (u : Test μ Ω) :
    Integrable (fun x => ‖u.val x‖^2) μ := by
  have hp : MemLp u.val (↑(2:ℕ)) μ := by simpa using square_mem u
  exact hp.integrable_norm_pow (by decide)

/-- An actual window, requiring a pointwise complex bound, the untranslated
real norm on the larger domain and equality on the real line. -/
def actual_window (n : ℕ)
    (hs : IsCompact s) (hsu : Function.support Q.val ⊆ s)
    (hQ : ∀ x ∈ s, ‖Q.val x‖ ≤ 1)
    (hu : IsOpen U) (hr : closedBall 0 r ⊆ U) (hr' : 0 < r)
    (hf : Regular U f) (hh : 0 < h) (hb : 0 ≤ B)
    (ht : ∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s,
      f (y,x) = Q.val x.val * u.val (x.val + y • v))
    (hc : ∀ y : ℝ, |y| ≤ r → MapsTo (· + y • v) s t)
    (hB : (∫ x in t, ‖u.val x‖^2 ∂μ) ≤ B^2)
    (hK : K^2 * μ.real s ≤ (B * Real.exp (d/h))^2)
    (hbig : ∀ z ∈ closedBall (0:ℂ) r, ∀ x : s, ‖f (z,x)‖ ≤ K) :
    Residual.Window (Lp ℂ 2 (μ.comap (Subtype.val : s → X)))
      (mult μ Ω Q) (coord μ Ω v) u n h r d B := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI := Boxes.subvolume μ hs
  let ν := μ.comap (Subtype.val : s → X)
  let F := continuousFamily hf
  refine ⟨Translate.family ν F, (l2_holomorphic ν hu hf).mono hr, ?_, ?_, fun j _ =>
    identify_jet hs hsu hu (hr (mem_closedBall_self hr'.le)) hf hh ht j⟩
  · intro z hz hi
    apply (Translate.norm_le ν F z hb).mpr
    refine Boxes.diameter μ hs u.val (integrable_squared u).integrableOn hB
      (fun y => y • v) hc (fun z x => F z x) ?_ z hz hi
    intro y hy x
    have hy' : (y:ℂ) ∈ U := hr (by simpa only [mem_closedBall,dist_zero_right,norm_real,
      Real.norm_eq_abs] using hy)
    dsimp only [F]
    rw [on_domain hf hy', ht y hy', norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hQ x x.property)
  · intro z hz
    apply (Translate.norm_le ν F z (by positivity : 0 ≤ B * Real.exp (d/h))).mpr
    apply Boxes.complex_bound μ hs (fun z x => F z x) hK _ z hz
    intro w hw x
    dsimp only [F]
    rw [on_domain hf (hr hw)]
    exact hbig w hw x


/-- An exponential type estimate for k on a fixed complex disc implies
the required bound on the translated, weighted function. Only values of
k, never its derivatives, enter the pointwise bound. -/
def weighted_window {ι : Type*} [Fintype ι] {l : Line (↥s) ι} {L q A₀ T C : ℝ}
    {G : s → ℝ} {k : ℂ × s → ℂ} (n : ℕ)
    (hs : IsCompact s) (hsu : Function.support Q.val ⊆ s)
    (hQ : ∀ x ∈ s, ‖Q.val x‖ ≤ 1)
    (hu : IsOpen U) (hr : closedBall 0 r ⊆ U) (hr' : 0 < r)
    (hmirror : MapsTo (conj : ℂ → ℂ) U U) (hsmall : ∀ z ∈ U, ‖z‖ ≤ 1/2)
    (hl : Small l) (hq : ‖q‖ ≤ 1) (hG : Continuous G) (hG' : ∀ x, 0 ≤ G x)
    (hk : Regular U k) (hh : 0 < h) (hb : 0 ≤ B) (hL : 0 ≤ L) (hA : h*L ≤ A₀)
    (ht : ∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s,
      (Real.exp (-L * ((W l q (y,x)).re + G x)) : ℂ) * k (y,x) =
      u.val (x.val + y • v))
    (hc : ∀ y : ℝ, |y| ≤ r → MapsTo (· + y • v) s t)
    (hB : (∫ x in t, ‖u.val x‖^2 ∂μ) ≤ B^2)
    (hK : (C * Real.exp ((A₀ * cost ι + T)/h))^2 * μ.real s ≤ (B * Real.exp (d/h))^2)
    (hbig : ∀ z ∈ closedBall (0:ℂ) r, ∀ x : s, ‖k (z,x)‖ ≤ C * Real.exp (T/h)) :
    Residual.Window (Lp ℂ 2 (μ.comap (Subtype.val : s → X)))
      (mult μ Ω Q) (coord μ Ω v) u n h r d B := by
  have hreg := regular_weighted hl hmirror hsmall hG hk L q
  have he := mul (fixed ((coeff_smooth Q).continuous.comp
    (continuous_subtype_val (p := fun x => x ∈ s)))) hreg
  refine actual_window n hs hsu hQ hu hr hr' he hh hb ?_ hc hB hK ?_
  · intro y hy x
    dsimp only [Function.comp_apply]
    rw [translated,ht y hy]
  · intro z hz x
    dsimp only [Function.comp_apply]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hQ x x.property)).trans
      (growth hl (hsmall z (hr hz)) hq (hG' x) hL hA hh (hbig z hz x))


/-- The collar may have a volume polynomial in 1/h. Only a fixed
increase of the exponent is needed for the coarse complex estimate.
The threshold depends on the normalizations C and V, but the resulting
exponential rate is independent of both normalizations. -/
theorem absorb_volume (m : ℕ) (C V A₀ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {h B D lam vol : ℝ}, 0 < h → h*L ≤ A₀ →
    0 ≤ lam → Real.exp (-5*lam*L) ≤ B →
    vol ≤ V*(1/h)^m →
    (C * Real.exp (D/h))^2 * vol ≤
      (B * Real.exp ((D + 5*lam*A₀ + 1)/h))^2 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Collars.absorb m (show (0:ℝ) < 2 by norm_num) (C^2*V))
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (max 0 N * A₀)]
    with L hL hLn
  intro h B D lam vol hh hA hlam hB hv
  have hbig : N ≤ 1/h := by
    have hm := mul_le_mul_of_nonneg_left hA (le_max_left (0:ℝ) N)
    have hn := mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) N) (mul_nonneg hh.le hL.le)
    rw [le_div_iff₀ hh]
    apply le_of_mul_le_mul_right _ hL
    linarith only [hm,hn,hLn]
  have h₁ : C^2 * vol ≤ Real.exp (2*(1/h)) := by
    apply le_trans _ (hN _ hbig)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h₂ : Real.exp (D/h + 1/h) ≤ B * Real.exp ((D+5*lam*A₀+1)/h) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp,← add_div]
    rw [← sub_le_iff_le_add,div_sub_div_same,div_le_iff₀ hh]
    linarith [mul_le_mul_of_nonneg_left hA hlam]
  calc
    _ = (C^2 * vol) * (Real.exp (D/h))^2 := by ring
    _ ≤ Real.exp (2*(1/h)) * (Real.exp (D/h))^2 :=
      mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = (Real.exp (D/h + 1/h))^2 := by
      rw [Real.exp_add, mul_pow, two_mul,Real.exp_add,sq (Real.exp (1/h)), mul_comm]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h₂ 2


/-- The large-L result is uniform in the small parameters. The same rate
works for the whole input, the collar and all the radial orders. A real
translation identity and the unshifted norm on the larger set are enough.
No pointwise bounds on derivatives of k enter this assertion. -/
theorem uniform_window {ι : Type*} [Fintype ι] (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (m : ℕ) (C V A₀ T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {μ : Measure X} [μ.IsAddHaarMeasure]
      {Ω s t : Set X} {Q : Coef X} {u : Test μ Ω} {v : X}
      {h r B q lam : ℝ} {G : s → ℝ} {k : ℂ × s → ℂ} {U : Set ℂ}
      (l : Line (↥s) ι) (n : ℕ),
    IsCompact s → Function.support Q.val ⊆ s → (∀ x ∈ s, ‖Q.val x‖ ≤ 1) →
    IsOpen U → closedBall 0 r ⊆ U → 0 < r →
    MapsTo (conj : ℂ → ℂ) U U → (∀ z ∈ U, ‖z‖ ≤ 1/2) →
    Small l → ‖q‖ ≤ 1 → Continuous G → (∀ x, 0 ≤ G x) →
    Regular U k → 0 < h → 0 ≤ lam → lam ≤ 1 →
    Real.exp (-5*lam*L) ≤ B → h*L ≤ A₀ →
    (∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s,
      (Real.exp (-L * ((W l q (y,x)).re + G x)) : ℂ) * k (y,x) =
      u.val (x.val + y • v)) →
    (∀ y : ℝ, |y| ≤ r → MapsTo (· + y • v) s t) →
    (∫ x in t, ‖u.val x‖^2 ∂μ) ≤ B^2 →
    μ.real s ≤ V*(1/h)^m →
    (∀ z ∈ closedBall (0:ℂ) r, ∀ x : s, ‖k (z,x)‖ ≤ C * Real.exp (T/h)) →
    Nonempty (Residual.Window (Lp ℂ 2 (μ.comap (Subtype.val : s → X)))
      (mult μ Ω Q) (coord μ Ω v) u n h r (A₀ * cost ι + T + 5*1*A₀ + 1) B) := by
  filter_upwards [absorb_volume m C V A₀, eventually_gt_atTop 0] with L hv hL
  intro μ _ Ω s t Q u v h r B q lam G k U l n hs hsu hQ hu hr hr' hmirror hsmall hl hq hG hG' hk hh _ hlam
    hb hA ht hc hB hvol hbig
  have hbase : Real.exp (-5*1*L) ≤ B :=
    (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hlam hL.le])).trans hb
  exact ⟨weighted_window n hs hsu hQ hu hr hr' hmirror hsmall hl hq hG hG' hk
    hh ((Real.exp_pos _).le.trans hb) hL.le hA ht hc hB
    (hv hh hA (by norm_num : (0:ℝ) ≤ 1) hbase hvol) hbig⟩

/-- Reconstitute the physical denominator from its translation polynomial.
Here a₀ stands for a−s−y²−|z|². The dot product is complex bilinear. -/
theorem physical_den {Y ι : Type*} [TopologicalSpace Y] [Fintype ι]
    (l : Line Y ι) {a₀ : ℝ} (p : ℂ × Y) (hd : 0 < l.d₀)
    (hc : l.dstar p.2 = (a₀ - ∑ i, (l.u₀ i)^2) / l.d₀) :
    den l p = ((a₀:ℂ) - ∑ i, ((l.u₀ i:ℂ) + l.d₀ * slope l i p)^2) / l.d₀ := by
  rw [den,hc,ofReal_div,ofReal_sub,ofReal_sum]
  simp_rw [ofReal_pow]
  have hne : (l.d₀ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  rw [eq_div_iff hne, sub_mul,div_mul_cancel₀ _ hne, Finset.sum_mul,sub_sub,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The potentially large Gaussian term is admitted with its exact
coefficient. The entire multiplier agrees with one from TestDomain when
restricted to the real translations through the region of interest. -/
def gaussian {Y : Type*} (b : Y → ℝ) (q δ A : ℝ) (x : Y) : ℝ :=
  q * (b x)^2 / (δ*A)^2

theorem gaussian_nonneg {Y : Type*} {qb δ A : ℝ} (b : Y → ℝ) (hb : 0 ≤ qb) (x : Y) :
    0 ≤ gaussian b qb δ A x := by
  unfold gaussian
  positivity

theorem gaussian_continuous {Y : Type*} [TopologicalSpace Y] {b : Y → ℝ}
    (hb : Continuous b) (qb δ A : ℝ) : Continuous (gaussian b qb δ A) :=
  (continuous_const.mul (hb.pow 2)).div_const _

omit [BorelSpace X] [μ.IsAddHaarMeasure] in
theorem weight_identity {ι : Type*} [Fintype ι] {l : Line (↥s) ι}
    {q L qb δ A : ℝ} {b : s → ℝ} {φ : Coef X} {k : ℂ × s → ℂ}
    (hp : ∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s, φ.val (x.val + y • v) =
      ((W l q (y,x)).re + gaussian b qb δ A x : ℝ))
    (hk : ∀ y : ℝ, (y:ℂ) ∈ U → ∀ x : s, k (y,x) = u.val (x.val + y • v))
    (y : ℝ) (hy : (y:ℂ) ∈ U) (x : s) :
    (Real.exp (-L * ((W l q (y,x)).re + gaussian b qb δ A x)) : ℂ) * k (y,x) =
    (mult μ Ω (weight L φ) u).val (x.val + y • v) := by
  change _ = Complex.exp (-(L:ℂ) * φ.val (x.val + y • v)) * u.val (x.val + y • v)
  rw [hk y hy x,hp y hy x,ofReal_exp,ofReal_mul,ofReal_neg]

end
end OnePatch.Reflected
