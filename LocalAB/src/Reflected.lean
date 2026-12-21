import Translate

/-!
Complex translations at fixed imaginary slope. The integral of interest
includes the real translation coordinate. We work over an arbitrary
compact integration set X. The z derivative alone is complex.
-/
namespace OnePatch.Reflected
open Complex MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate
noncomputable section

variable {X : Type*} [TopologicalSpace X] {U : Set ℂ}
  {f g : ℂ × X → ℂ}

/-- One complex derivative with continuous dependence on all integration
variables. Higher derivatives will follow from holomorphy in C(X,ℂ). -/
def Regular (U : Set ℂ) (f : ℂ × X → ℂ) : Prop :=
  ContinuousOn f (U ×ˢ univ) ∧
  ∃ g : ℂ × X → ℂ, ContinuousOn g (U ×ˢ univ) ∧
    ∀ z ∈ U, ∀ x, HasDerivAt (fun w => f (w,x)) (g (z,x)) z

theorem fixed {a : X → ℂ} (ha : Continuous a) :
    Regular U (fun p => a p.2) :=
  ⟨(ha.comp continuous_snd).continuousOn, fun _ => 0, continuousOn_const,
    fun z _ x => hasDerivAt_const z (a x)⟩

theorem param : Regular U (fun p : ℂ × X => p.1) :=
  ⟨continuous_fst.continuousOn, fun _ => 1, continuousOn_const,
    fun z _ _ => hasDerivAt_id' z⟩

theorem scalar (a : ℂ) : Regular U (fun _ : ℂ × X => a) :=
  fixed (a := fun _ => a) continuous_const

theorem add (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun p => f p + g p) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  obtain ⟨cg,g',cg',dg⟩ := hg
  exact ⟨cf.add cg, _,cf'.add cg', fun z hz x => (df z hz x).add (dg z hz x)⟩

theorem sub (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun p => f p - g p) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  obtain ⟨cg,g',cg',dg⟩ := hg
  exact ⟨cf.sub cg, _,cf'.sub cg', fun z hz x => (df z hz x).sub (dg z hz x)⟩

theorem mul (hf : Regular U f) (hg : Regular U g) :
    Regular U (fun p => f p * g p) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  obtain ⟨cg,g',cg',dg⟩ := hg
  exact ⟨cf.mul cg, _,(cf'.mul cg).add (cf.mul cg'),
    fun z hz x => (df z hz x).mul (dg z hz x)⟩

theorem div (hf : Regular U f) (hg : Regular U g)
    (hn : ∀ p ∈ U ×ˢ (univ : Set X), g p ≠ 0) :
    Regular U (fun p => f p / g p) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  obtain ⟨cg,g',cg',dg⟩ := hg
  exact ⟨cf.div cg hn, _, ((cf'.mul cg).sub (cf.mul cg')).div (cg.pow 2)
    (fun p hp => pow_ne_zero 2 (hn p hp)), fun z hz x =>
      (df z hz x).div (dg z hz x) (hn _ ⟨hz,mem_univ _⟩)⟩

theorem pow (hf : Regular U f) (n : ℕ) :
    Regular U (fun p => f p ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact scalar 1
  | succ n ih => simp only [pow_succ]; exact mul ih hf

theorem exp (hf : Regular U f) :
    Regular U (fun p => Complex.exp (f p)) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  exact ⟨cf.cexp, _,cf.cexp.mul cf',fun z hz x => (df z hz x).cexp⟩

theorem sum {ι : Type*} [Fintype ι] {a : ι → ℂ × X → ℂ}
    (ha : ∀ i, Regular U (a i)) :
    Regular U (fun p => ∑ i, a i p) := by
  choose b cb db using fun i => (ha i).2
  refine ⟨continuousOn_finset_sum _ (fun i _ => (ha i).1),
    fun p => ∑ i, b i p, continuousOn_finset_sum _ (fun i _ => cb i), ?_⟩
  intro z hz x
  exact HasDerivAt.sum (A := fun i w => a i (w,x)) (A' := fun i => b i (z,x))
    (fun i _ => db i z hz x)

theorem mirrored_derivative {a : ℂ → ℂ} {z b : ℂ} (h : HasDerivAt a b (conj z)) :
    HasDerivAt (fun w => conj (a (conj w))) (conj b) z := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using (continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa only [mem_compl_iff,mem_singleton_iff,map_eq_zero] using ht
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [Function.comp_def, smul_eq_mul, map_mul, map_sub, map_add,
    map_inv₀, conj_conj] using (continuous_conj.tendsto b).comp (h.comp hc)

/-- Formula (4.1) averages f with this mirror. -/
def mirror (f : ℂ × X → ℂ) (p : ℂ × X) := conj (f (conj p.1,p.2))

theorem continuous_mirror (hu : MapsTo (conj : ℂ → ℂ) U U)
    (hf : ContinuousOn f (U ×ˢ univ)) : ContinuousOn (mirror f) (U ×ˢ univ) :=
  continuous_conj.comp_continuousOn
    (hf.comp ((continuous_conj.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun _ hp => ⟨hu hp.1,hp.2⟩))

theorem mirrored (hu : MapsTo (conj : ℂ → ℂ) U U)
    (hf : Regular U f) : Regular U (mirror f) := by
  obtain ⟨cf,f',cf',df⟩ := hf
  exact ⟨continuous_mirror hu cf, mirror f',continuous_mirror hu cf',
    fun z hz x => mirrored_derivative (df _ (hu hz) x)⟩

/-- The real Gaussian exponent is independent of the translation parameter. -/
def reflection (f : ℂ × X → ℂ) (G : X → ℝ) (p : ℂ × X) :=
  (f p + mirror f p) / 2 + (G p.2 : ℂ)

theorem reflected (hu : MapsTo (conj : ℂ → ℂ) U U)
    (hf : Regular U f) {G : X → ℝ} (hG : Continuous G) :
    Regular U (reflection f G) :=
  add (div (add hf (mirrored hu hf)) (scalar 2) (fun _ _ => by norm_num))
    (fixed (continuous_ofReal.comp hG))

omit [TopologicalSpace X] in
theorem real_translate (f : ℂ × X → ℂ) (G : X → ℝ) (z : ℂ) (hz : z.im = 0) (x : X) :
    reflection f G (z,x) = ((f (z,x)).re + G x : ℝ) := by
  simp only [reflection,mirror,conj_eq_iff_im.mpr hz,add_conj,ofReal_add,
    ofReal_mul,ofReal_ofNat]
  ring


/-- A family of real directions (a,e) in (r,U). The coefficient dstar
is D₀ at B=0. The function E is S²+Y²+|Z|². B already includes iβ. -/
structure Line (X ι : Type*) [TopologicalSpace X] where
  r : C(X,ℝ)
  B : ι → C(X,ℂ)
  dstar : C(X,ℝ)
  E : C(X,ℝ)
  d₀ : ℝ
  u₀ : ι → ℝ
  a : ℝ
  e : ι → ℝ

variable {ι : Type*} (l : Line X ι)

def radial (p : ℂ × X) : ℂ := l.r p.2 + p.1 * (l.a : ℂ)
def slope (i : ι) (p : ℂ × X) : ℂ := l.B i p.2 + p.1 * (l.e i : ℂ)

theorem regular_radial : Regular U (radial l) :=
  add (fixed (continuous_ofReal.comp l.r.continuous)) (mul param (scalar _))

theorem regular_slope (i : ι) : Regular U (slope l i) :=
  add (fixed (l.B i).continuous) (mul param (scalar _))

variable [Fintype ι]

def den (p : ℂ × X) : ℂ :=
  l.dstar p.2 - ∑ i, (2 * (l.u₀ i : ℂ) * slope l i p + (l.d₀ : ℂ) * slope l i p ^ 2)

def penalty (p : ℂ × X) : ℂ :=
  (radial l p - 1)^2 + l.E p.2 + ∑ i, slope l i p ^ 2

def W (q : ℝ) (p : ℂ × X) : ℂ :=
  radial l p ^ 2 / den l p ^ 4 + (q : ℂ) * penalty l p

theorem regular_den : Regular U (den l) := by
  unfold den
  refine sub (fixed (continuous_ofReal.comp l.dstar.continuous)) ?_
  apply sum
  intro i
  exact add (mul (scalar _) (regular_slope l i))
    (mul (scalar _) (pow (regular_slope l i) 2))

theorem regular_penalty : Regular U (penalty l) := by
  unfold penalty
  refine add (add (pow (sub (regular_radial l) (scalar 1)) 2)
    (fixed (continuous_ofReal.comp l.E.continuous))) ?_
  apply sum
  exact fun i => pow (regular_slope l i) 2

theorem regular_W (q : ℝ) (hn : ∀ p ∈ U ×ˢ (univ : Set X), den l p ≠ 0) :
    Regular U (W l q) :=
  add (div (pow (regular_radial l) 2) (pow (regular_den l) 4)
    (fun p hp => pow_ne_zero 4 (hn p hp))) (mul (scalar _) (regular_penalty l))

/-- Uniform bounds on the centre data and direction. -/
structure Small : Prop where
  a : ‖l.a‖ ≤ 1
  e : ∀ i, ‖l.e i‖ ≤ 1
  r : ∀ x, ‖l.r x - 1‖ ≤ 1/2
  B : ∀ i x, ‖l.B i x‖ ≤ 1/2
  d : ∀ x, ‖l.dstar x - 1‖ ≤ 1/4
  E : ∀ x, ‖l.E x‖ ≤ 1
  size : ∑ i, (2 * ‖l.u₀ i‖ + ‖l.d₀‖) ≤ 1/4

variable {l} {p : ℂ × X}

theorem slope_le (h : Small l) (hp : ‖p.1‖ ≤ 1/2) (i : ι) : ‖slope l i p‖ ≤ 1 := by
  unfold slope
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_real]
  linarith [(h.B i p.2), mul_le_of_le_one_right (norm_nonneg p.1) (h.e i)]

theorem radial_le (h : Small l) (hp : ‖p.1‖ ≤ 1/2) :
    ‖radial l p - 1‖ ≤ 1 ∧ ‖radial l p‖ ≤ 2 := by
  have h₀ : ‖radial l p - 1‖ ≤ 1 := by
    unfold radial
    rw [add_sub_right_comm, ← ofReal_one, ← ofReal_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_real,norm_mul,norm_real]
    linarith [h.r p.2, mul_le_of_le_one_right (norm_nonneg p.1) h.a]
  exact ⟨h₀,by linarith [norm_sub_norm_le (radial l p) (1:ℂ), norm_one (α := ℂ)]⟩

theorem den_le (h : Small l) (hp : ‖p.1‖ ≤ 1/2) : 1/2 ≤ ‖den l p‖ := by
  have hi (i : ι) :
      ‖2 * (l.u₀ i : ℂ) * slope l i p + (l.d₀ : ℂ) * slope l i p ^ 2‖ ≤
      2 * ‖l.u₀ i‖ + ‖l.d₀‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,norm_pow,norm_ofNat]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (slope_le h hp i))
      (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (slope_le h hp i)))
  have hs := (norm_sum_le_of_le Finset.univ (fun i _ => hi i)).trans h.size
  have hc := h.d p.2
  have hl : 3/4 ≤ ‖(l.dstar p.2 : ℂ)‖ := by
    rw [norm_real]
    linarith [norm_sub_norm_le (1:ℝ) (l.dstar p.2), norm_one (α := ℝ),
      norm_sub_rev (l.dstar p.2) (1:ℝ)]
  unfold den
  exact le_trans (by linarith) (norm_sub_norm_le _ _)


/-- The cost has no dependence on β, h, A, d₀ or q. -/
def cost (ι : Type*) [Fintype ι] : ℝ := 66 + Fintype.card ι

theorem W_le (h : Small l) (hp : ‖p.1‖ ≤ 1/2)
    {q : ℝ} (hq : ‖q‖ ≤ 1) : ‖W l q p‖ ≤ cost ι := by
  obtain ⟨h₁,h₂⟩ := radial_le h hp
  have hd := den_le h hp
  have hr : ‖radial l p ^ 2 / den l p ^ 4‖ ≤ 64 := by
    rw [norm_div,norm_pow,norm_pow,div_le_iff₀ (pow_pos (by linarith : 0 < ‖den l p‖) 4)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
      pow_le_pow_left₀ (by norm_num) hd 4]
  have hs : ‖∑ i, slope l i p ^ 2‖ ≤ (Fintype.card ι : ℝ) := by
    refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
    · intro i _
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (slope_le h hp i)
    · simp
  have ht : ‖(radial l p - 1)^2 + (l.E p.2 : ℂ)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow,norm_real]
    linarith [h.E p.2, pow_le_one₀ (n := 2) (norm_nonneg _) h₁]
  unfold W
  refine (norm_add_le _ _).trans (add_le_add hr
    (?_ : ‖(q:ℂ) * penalty l p‖ ≤ 2 + (Fintype.card ι : ℝ)) |>.trans ?_)
  · rw [norm_mul,norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans
      ((norm_add_le _ _).trans (add_le_add ht hs))
  · unfold cost
    linarith

variable (l)

def weighted (L q : ℝ) (G : X → ℝ) (k : ℂ × X → ℂ) (p : ℂ × X) :=
  Complex.exp (-(L:ℂ) * reflection (W l q) G p) * k p

theorem translated (L q : ℝ) (G : X → ℝ) (k : ℂ × X → ℂ) (t : ℝ) (x : X) :
    weighted l L q G k (t,x) =
      (Real.exp (-L * ((W l q (t,x)).re + G x)) : ℂ) * k (t,x) := by
  unfold weighted
  rw [real_translate _ _ _ (ofReal_im t), ofReal_exp, ofReal_mul, ofReal_neg]

variable {l} {L q A₀ h T C : ℝ} {G : X → ℝ} {k : ℂ × X → ℂ}

theorem regular_weighted (hs : Small l) (hu : MapsTo (conj : ℂ → ℂ) U U)
    (hr : ∀ z ∈ U, ‖z‖ ≤ 1/2) (hG : Continuous G) (hk : Regular U k)
    (L q : ℝ) : Regular U (weighted l L q G k) := by
  have hn (p) (hp : p ∈ U ×ˢ (univ : Set X)) : den l p ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (den_le hs (hr p.1 hp.1)))
  exact mul (exp (mul (scalar _) (reflected hu (regular_W l q hn) hG))) hk

theorem growth (hs : Small l) (hp : ‖p.1‖ ≤ 1/2)
    (hq : ‖q‖ ≤ 1) (hG : 0 ≤ G p.2) (hL : 0 ≤ L) (hA : h*L ≤ A₀) (hh : 0 < h)
    (hk : ‖k p‖ ≤ C * Real.exp (T/h)) :
    ‖weighted l L q G k p‖ ≤ C * Real.exp ((A₀ * cost ι + T)/h) := by
  have h₁ := W_le hs hp hq
  have h₂ : ‖mirror (W l q) p‖ ≤ cost ι := by
    rw [mirror,norm_conj]
    exact W_le hs (by simpa using hp) hq
  have hr : -cost ι ≤ (reflection (W l q) G p).re := by
    have hm : ‖(W l q p + mirror (W l q) p)/2‖ ≤ cost ι := by
      rw [norm_div,norm_ofNat]
      linarith [norm_add_le (W l q p) (mirror (W l q) p)]
    have h₃ := (neg_le_abs _).trans ((abs_re_le_norm _).trans hm)
    rw [reflection,add_re,ofReal_re]
    linarith
  have he : ‖Complex.exp (-(L:ℂ) * reflection (W l q) G p)‖ ≤
      Real.exp (A₀ * cost ι / h) := by
    rw [norm_exp,Real.exp_le_exp,neg_mul,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    have hcost : 0 ≤ cost ι := (norm_nonneg _).trans h₁
    calc
      _ ≤ L * cost ι := by linarith [mul_le_mul_of_nonneg_left hr hL]
      _ ≤ _ := by rw [le_div_iff₀ hh]; linarith [mul_le_mul_of_nonneg_right hA hcost]
  rw [weighted,norm_mul,add_div,Real.exp_add,mul_left_comm C]
  exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)

section Families
variable [CompactSpace X]

def continuousFamily (hf : Regular U f) := Translate.pack f hf.1

omit [CompactSpace X] in
theorem on_domain (hf : Regular U f) {z : ℂ} (hz : z ∈ U) (x : X) :
    continuousFamily hf z x = f (z,x) :=
  Translate.pack_apply hf.1 hz x

theorem holomorphic (hu : IsOpen U) (hf : Regular U f) :
    DifferentiableOn ℂ (continuousFamily hf) U := by
  obtain ⟨g,hg,hd⟩ := hf.2
  intro z hz
  have hd' (w : ℂ) (hw : w ∈ U) (x : X) :
      HasDerivAt (fun t => continuousFamily hf t x) (Translate.pack g hg w x) w := by
    rw [Translate.pack_apply hg hw]
    refine (hd w hw x).congr_of_eventuallyEq ?_
    filter_upwards [hu.mem_nhds hw] with t ht
    exact on_domain hf ht x
  have hg' : ContinuousOn (fun p : ℂ × X => Translate.pack g hg p.1 p.2)
      (U ×ˢ univ) := hg.congr (fun _ hp => Translate.pack_apply hg hp.1 _)
  exact (Translate.derivative (hu.mem_nhds hz) hd' hg').differentiableAt.differentiableWithinAt

theorem diff_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {a : ℂ → E} (hu : IsOpen U) (ha : DifferentiableOn ℂ a U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n a) U := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hu

theorem project {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {a : ℂ → E} (P : E →L[ℂ] F)
    (hu : IsOpen U) (ha : DifferentiableOn ℂ a U) (n : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv n (P ∘ a) z = P (iteratedDeriv n a z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (P ∘ a) =ᶠ[𝓝 z] P ∘ iteratedDeriv n a := by
      filter_upwards [hu.mem_nhds hz] with t ht
      exact ih ht
    have hd := ((diff_iterate hu ha n) z hz).differentiableAt (hu.mem_nhds hz)
    rw [iteratedDeriv_succ,iteratedDeriv_succ,he.deriv_eq]
    exact (P.hasFDerivAt.comp_hasDerivAt z hd.hasDerivAt).deriv


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {base : X → Y} {b : X → ℂ} {v : Y} {s : ℕ → Y → ℂ}

/-- Evaluation on the real axis identifies all jets with repeated real
Fréchet derivatives, using only the zeroth-order identity there. The
fixed multiplier b need not be extended to complex translation values. -/
theorem jet_eq (hu : IsOpen U) (hf : Regular U f)
    (hs : ∀ i y, HasFDerivAt (s i) (fderiv ℝ (s i) y) y)
    (hd : ∀ i y, s (i+1) y = fderiv ℝ (s i) y v)
    (ht : ∀ t : ℝ, (t:ℂ) ∈ U → ∀ x, f (t,x) = b x * s 0 (base x + t • v))
    (j : ℕ) (t : ℝ) (h : (t:ℂ) ∈ U) (x : X) :
    iteratedDeriv j (continuousFamily hf) t x = b x * s j (base x + t • v) := by
  induction j generalizing t with
  | zero => rw [iteratedDeriv_zero,on_domain hf h,ht t h]
  | succ j ih =>
    have he : (fun u : ℝ => iteratedDeriv j (continuousFamily hf) u x)
        =ᶠ[𝓝 t] (fun u => b x * s j (base x + u • v)) := by
      filter_upwards [continuous_ofReal.continuousAt (hu.mem_nhds h)] with u hu'
      exact ih u hu'
    have hdj := ((diff_iterate hu (holomorphic hu hf) j) t h).differentiableAt
      (hu.mem_nhds h)
    have hL : HasDerivAt (fun z => iteratedDeriv j (continuousFamily hf) z x)
        (deriv (iteratedDeriv j (continuousFamily hf)) t x) (t:ℂ) :=
      (ContinuousMap.evalCLM ℂ (M := ℂ) x).hasFDerivAt.comp_hasDerivAt (t:ℂ) hdj.hasDerivAt
    have ht' : HasDerivAt (fun u : ℝ => base x + u • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add (base x)
    have hR := ((hs j _).comp_hasDerivAt t ht').const_mul (b x)
    rw [iteratedDeriv_succ,hd,← hL.comp_ofReal.deriv,he.deriv_eq]
    exact hR.deriv

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

theorem l2_holomorphic (hu : IsOpen U) (hf : Regular U f) :
    DifferentiableOn ℂ (Translate.family μ (continuousFamily hf)) U := by
  intro z hz
  exact ((ContinuousMap.toLp (E := ℂ) 2 μ ℂ).hasFDerivAt.comp_hasDerivAt z
    (((holomorphic hu hf) z hz).differentiableAt (hu.mem_nhds hz)).hasDerivAt).differentiableAt.differentiableWithinAt

theorem l2_jet (hu : IsOpen U) (hf : Regular U f)
    (hs : ∀ i y, HasFDerivAt (s i) (fderiv ℝ (s i) y) y)
    (hd : ∀ i y, s (i+1) y = fderiv ℝ (s i) y v)
    (ht : ∀ t : ℝ, (t:ℂ) ∈ U → ∀ x, f (t,x) = b x * s 0 (base x + t • v))
    (j : ℕ) (h : (0:ℂ) ∈ U) :
    ‖iteratedDeriv j (Translate.family μ (continuousFamily hf)) 0‖ ^ 2 =
      ∫ x, ‖b x * s j (base x)‖^2 ∂μ := by
  have he := project (ContinuousMap.toLp (E := ℂ) 2 μ ℂ) hu (holomorphic hu hf) j h
  change iteratedDeriv j (Translate.family μ (continuousFamily hf)) 0 =
    Translate.family μ (iteratedDeriv j (continuousFamily hf)) 0 at he
  rw [he,Translate.norm_sq]
  apply integral_congr_ae
  refine Eventually.of_forall (fun x => ?_)
  have h₀ := jet_eq hu hf hs hd ht j 0 (by simpa using h) x
  rw [ofReal_zero,zero_smul,add_zero] at h₀
  exact congrArg (fun z : ℂ => ‖z‖^2) h₀

end Families

end
end OnePatch.Reflected
