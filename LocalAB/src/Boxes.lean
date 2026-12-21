import Link

/-!
Scaled boxes for the contour estimate. The product norm on Coord is the maximum
of the five block norms. A choice of Euclidean space for V gives the Euclidean
vector blocks. We integrate the translated function over a compact subtype of
the ambient space, with the restriction of the same Haar measure. Translation
of the real coordinates leaves the imaginary coordinate fixed.
-/
namespace OnePatch.Boxes
open Set Metric MeasureTheory Filter
noncomputable section

abbrev Coord (V : Type*) := ℝ × ℝ × V × V × ℝ
abbrev Phase (V : Type*) := Coord V × V

section Geometry

variable {V : Type*} [NormedAddCommGroup V]

/-- S, Y, Z, U, r in scaled coordinates. -/
def centre (V : Type*) [Zero V] : Coord V := (0,0,0,0,1)

def Q (V : Type*) [NormedAddCommGroup V] (t : ℝ) : Set (Coord V) :=
  ball (centre V) t

def closedQ (V : Type*) [NormedAddCommGroup V] (t : ℝ) : Set (Coord V) :=
  closedBall (centre V) t

/-- b is the imaginary half-width δ A. -/
def omega (V : Type*) [NormedAddCommGroup V] (c b j : ℝ) : Set (Phase V) :=
  Q V (j*c) ×ˢ ball 0 (j*b)

def closedOmega (V : Type*) [NormedAddCommGroup V] (c b j : ℝ) : Set (Phase V) :=
  closedQ V (j*c) ×ˢ closedBall 0 (j*b)

/-- The larger region on which the mass is exponentially small. -/
def outer (V : Type*) [NormedAddCommGroup V] (c b : ℝ) : Set (Phase V) :=
  omega V c b 3 \ omega V c b (3/4)

/-- Compact support allowed for the auxiliary multiplier, with room for
the entire cutoff transition. -/
def collar (V : Type*) [NormedAddCommGroup V] (c b : ℝ) : Set (Phase V) :=
  closedOmega V c b (33/16) \ omega V c b (15/16)

def shift (t : ℝ) (u : V) : Coord V := (0,0,0,u,t)

theorem mem_Q (x : Coord V) (c : ℝ) :
    x ∈ Q V c ↔ |x.1| < c ∧ |x.2.1| < c ∧ ‖x.2.2.1‖ < c ∧
      ‖x.2.2.2.1‖ < c ∧ |x.2.2.2.2 - 1| < c := by
  simp only [Q, mem_ball, centre, Prod.dist_eq, max_lt_iff, dist_zero_right,
    Real.norm_eq_abs, Real.dist_eq]

theorem norm_shift (t : ℝ) (u : V) :
    ‖shift t u‖ = max ‖u‖ |t| := by
  have h := le_trans (norm_nonneg u) (le_max_left ‖u‖ |t|)
  simp only [shift, Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right h]

variable {c b t : ℝ} {u : V}

theorem shift_wide (hc : 0 < c) (ht : t ≤ 3*c) (d : Coord V) (hd : ‖d‖ ≤ c) :
    MapsTo (· + d) (closedQ V t) (Q V (6*c)) := by
  intro x hx
  change dist x (centre V) ≤ t at hx
  change dist (x + d) (centre V) < 6*c
  have h := dist_triangle (x + d) x (centre V)
  rw [add_comm x d, dist_add_self_left] at h
  rw [add_comm x d]
  linarith only [h, hx, ht, hd, hc]

theorem shift_full (hc : 0 < c) (hb : 0 < b) (d : Coord V) (hd : ‖d‖ ≤ c/8) :
    MapsTo (· + (d,0)) (closedOmega V c b (33/16)) (omega V c b 3) := by
  rintro ⟨x,β⟩ ⟨hx,hβ⟩
  change dist x (centre V) ≤ (33/16)*c at hx
  change dist β 0 ≤ (33/16)*b at hβ
  change dist (x+d) (centre V) < 3*c ∧ dist (β+0) 0 < 3*b
  have h := dist_triangle (x+d) x (centre V)
  rw [add_comm x d, dist_add_self_left] at h
  rw [add_comm x d, add_zero]
  constructor
  · linarith only [h, hx, hd, hc]
  · linarith only [hβ, hb]

theorem shift_collar (hc : 0 < c) (hb : 0 < b) (d : Coord V) (hd : ‖d‖ ≤ c/8) :
    MapsTo (· + (d,0)) (collar V c b) (outer V c b) := by
  rintro ⟨x,β⟩ ⟨hx,ho⟩
  refine ⟨shift_full hc hb d hd hx, fun hi => ho ?_⟩
  change dist (x+d) (centre V) < (3/4)*c ∧ dist (β+0) 0 < (3/4)*b at hi
  change dist x (centre V) < (15/16)*c ∧ dist β 0 < (15/16)*b
  have h := dist_triangle x (x+d) (centre V)
  rw [add_comm x d, dist_add_self_right] at h
  rw [add_comm x d, add_zero] at hi
  constructor
  · linarith only [h, hi.1, hd, hc]
  · linarith only [hi.2, hb]

theorem contains_transition (hc : 0 < c) (hb : 0 < b) :
    closedOmega V c b 2 \ omega V c b 1 ⊆ collar V c b := by
  rintro ⟨x,β⟩ ⟨⟨hx,hβ⟩,ho⟩
  change dist x (centre V) ≤ 2*c at hx
  change dist β 0 ≤ 2*b at hβ
  refine ⟨⟨?_,?_⟩,fun hi => ho ?_⟩
  · change dist x (centre V) ≤ (33/16)*c
    linarith only [hx, hc]
  · change dist β 0 ≤ (33/16)*b
    linarith only [hβ,hb]
  · change dist x (centre V) < (15/16)*c ∧ dist β 0 < (15/16)*b at hi
    change dist x (centre V) < 1*c ∧ dist β 0 < 1*b
    constructor
    · linarith only [hi.1, hc]
    · linarith only [hi.2, hb]

def energy (x : Coord V) : ℝ := x.1^2 + x.2.1^2 + ‖x.2.2.1‖^2 +
    ‖x.2.2.2.1‖^2 + (x.2.2.2.2 - 1)^2

theorem energy_nonneg (x : Coord V) : 0 ≤ energy x := by
  unfold energy
  positivity

theorem energy_upper {x : Coord V} (hx : x ∈ closedQ V t) : energy x ≤ 5*t^2 := by
  simp only [closedQ, mem_closedBall, centre, Prod.dist_eq, max_le_iff,
    dist_zero_right, Real.norm_eq_abs, Real.dist_eq] at hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx
  have hr {a : ℝ} (h : |a| ≤ t) : a^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold energy
  linarith only [hr h₁,hr h₂,pow_le_pow_left₀ (norm_nonneg _) h₃ 2,
    pow_le_pow_left₀ (norm_nonneg _) h₄ 2,hr h₅]

theorem energy_lower {x : Coord V} (ht : 0 ≤ t) (hx : x ∉ Q V t) : t^2 ≤ energy x := by
  rw [mem_Q] at hx
  by_contra! h
  have aux {a : ℝ} (ha : a^2 ≤ energy x) : |a| < t := by
    by_contra! hn
    exact (not_le_of_gt h) ((pow_le_pow_left₀ ht hn 2).trans (by rw [sq_abs]; exact ha))
  unfold energy at aux
  have h₁ := sq_nonneg x.1
  have h₂ := sq_nonneg x.2.1
  have h₃ := sq_nonneg ‖x.2.2.1‖
  have h₄ := sq_nonneg ‖x.2.2.2.1‖
  have h₅ := sq_nonneg (x.2.2.2.2-1)
  apply hx
  refine ⟨aux ?_,aux ?_,?_,?_,aux ?_⟩
  · linarith only [h₂,h₃,h₄,h₅]
  · linarith only [h₁,h₃,h₄,h₅]
  · rw [← abs_norm]
    apply aux
    linarith only [h₁,h₂,h₄,h₅]
  · rw [← abs_norm]
    apply aux
    linarith only [h₁,h₂,h₃,h₅]
  · linarith only [h₁,h₂,h₃,h₄]

theorem outer_alternative (hc : 0 ≤ c) {x : Coord V} {β : V}
    (hx : (x,β) ∈ outer V c b) :
    (3*c/4)^2 ≤ energy x ∨ 3*b/4 ≤ ‖β‖ := by
  refine or_iff_not_imp_right.mpr fun h => energy_lower (by positivity) fun hi => ?_
  apply hx.2
  refine ⟨?_,?_⟩
  · change x ∈ Q V (3/4*c)
    rwa [show (3:ℝ)/4*c = 3*c/4 by ring]
  · change dist β 0 < 3/4*b
    rw [dist_zero_right]
    linarith only [not_le.mp h]

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem compact_Q (t : ℝ) : IsCompact (closedQ V t) :=
  isCompact_closedBall _ _

theorem compact_full (c b j : ℝ) : IsCompact (closedOmega V c b j) :=
  (compact_Q _).prod (isCompact_closedBall _ _)

theorem compact_collar (c b : ℝ) : IsCompact (collar V c b) :=
  (compact_full c b _).diff (isOpen_ball.prod isOpen_ball)

end Geometry

section Integration
variable {X H : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] {s t : Set X} (μ : Measure X) [μ.IsAddHaarMeasure]

theorem subvolume (hs : IsCompact s) :
    IsFiniteMeasure (μ.comap (Subtype.val : s → X)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply, image_univ,
    Subtype.range_coe]
  exact hs.measure_lt_top

/-- Translation invariance at the level of the squared norm integral.
Integrability is only required on the larger box. -/
theorem translated (d : X) (hinc : MapsTo (· + d) s t) (f : X → H)
    (hf : IntegrableOn (fun x => ‖f x‖^2) t μ) :
    (∫ x in s, ‖f (x+d)‖^2 ∂μ) ≤ ∫ x in t, ‖f x‖^2 ∂μ := by
  let A := (fun x => x+d) '' s
  have he := (measurableEmbedding_addRight d).setIntegral_map (μ := μ)
    (fun x => ‖f x‖^2) A
  rw [map_add_right_eq_self, show (fun x => x+d) ⁻¹' A = s from
    (add_left_injective d).preimage_image s] at he
  rw [← he]
  exact setIntegral_mono_set hf (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall fun _ hx => hinc.image_subset hx)

/-- Covers a fixed smooth multiplier on the translation domain by imposing
a norm inequality on the real slices only. -/
theorem diameter (hs : IsCompact s) (f : X → H) (hf : IntegrableOn (fun x => ‖f x‖^2) t μ)
    {B r : ℝ} (hbound : (∫ x in t, ‖f x‖^2 ∂μ) ≤ B^2)
    (d : ℝ → X) (hinc : ∀ y, |y| ≤ r → MapsTo (· + d y) s t)
    (F : ℂ → s → H)
    (he : ∀ y : ℝ, |y| ≤ r → ∀ x : s, ‖F y x‖ ≤ ‖f (x.val + d y)‖) :
    ∀ z ∈ closedBall (0:ℂ) r, z.im = 0 →
      (∫ x : s, ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤ B^2 := by
  intro z hz hi
  rw [mem_closedBall,dist_zero_right] at hz
  have hy := (Complex.abs_re_le_norm z).trans hz
  let D := d z.re
  have hz' : (z.re : ℂ) = z := Complex.ext rfl (by rw [Complex.ofReal_im,hi])
  have ht := (translated μ D (hinc _ hy) f hf).trans hbound
  rw [← integral_subtype_comap hs.measurableSet (fun x => ‖f (x+D)‖^2)] at ht
  have hfi := hf.mono_set (hinc _ hy).image_subset
  rw [← map_add_right_eq_self μ D] at hfi
  have hfi' := (measurableEmbedding_addRight D).integrableOn_map_iff.mp hfi
  rw [(add_left_injective D).preimage_image] at hfi'
  have hsfi := ((MeasurableEmbedding.subtype_coe hs.measurableSet).integrable_map_iff
    (μ := μ.comap Subtype.val) (g := fun x => ‖f (x+D)‖^2))
  rw [map_comap_subtype_coe hs.measurableSet] at hsfi
  refine le_trans ?_ ht
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _)) (hsfi.mp hfi')
  exact Eventually.of_forall (fun x => pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [hz',D] using he _ hy x) 2)

/-- Convert a pointwise complex estimate to the L² disc hypothesis on
the compact domain with the original measure. -/
theorem complex_bound (hs : IsCompact s) {r B K : ℝ} (F : ℂ → s → H)
    (hK : K^2 * μ.real s ≤ B^2)
    (hf : ∀ z ∈ closedBall (0:ℂ) r, ∀ x, ‖F z x‖ ≤ K) :
    ∀ z ∈ closedBall (0:ℂ) r, (∫ x : s, ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤ B^2 := by
  intro z hz
  letI := subvolume μ hs
  have he := norm_integral_le_of_norm_le_const (μ := μ.comap (Subtype.val : s → X))
    (f := fun x => ‖F z x‖^2) (C := K^2) (Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf z hz x) 2))
  rw [Measure.real_def,(MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply,
    image_univ,Subtype.range_coe,Real.norm_eq_abs] at he
  exact ((le_abs_self _).trans he).trans hK

end Integration

section Diameters

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] {c b B t : ℝ}

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem shift_dir (a : ℝ) (u : V) (ha : |a| ≤ 1) (hu : ‖u‖ ≤ 1) (y : ℝ) :
    ‖shift (y*a) (y • u)‖ ≤ |y| := by
  rw [norm_shift,norm_smul,Real.norm_eq_abs,abs_mul]
  exact max_le (mul_le_of_le_one_right (abs_nonneg _) hu)
    (mul_le_of_le_one_right (abs_nonneg _) ha)

/-- Diameter hypothesis for the unpenalized first translation.
This works for the core t=c/100 as well as for t=3c. -/
theorem real_diameter (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (hc : 0 < c) (ht : t ≤ 3*c) (u : V) (hu : ‖u‖ ≤ 1)
    (f : Coord V → H) (hf : IntegrableOn (fun x => ‖f x‖^2) (Q V (6*c)) μ)
    (hbound : (∫ x in Q V (6*c), ‖f x‖^2 ∂μ) ≤ B^2)
    (F : ℂ → closedQ V t → H)
    (he : ∀ y : ℝ, |y| ≤ c → ∀ x : closedQ V t, F y x = f (x.val + shift 0 (y • u))) :
    ∀ z ∈ closedBall (0:ℂ) c, z.im = 0 →
      (∫ x : closedQ V t, ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤ B^2 := by
  apply diameter μ (compact_Q t) f hf hbound (fun y => shift 0 (y • u))
  · intro y hy
    apply shift_wide hc ht
    rw [norm_shift,abs_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hy
  · intro y hy x
    exact le_of_eq (congrArg norm (he y hy x))

variable (μ : Measure (Phase V)) [μ.IsAddHaarMeasure]

/-- Diameter estimate for the uncut weighted function or a weighted
base derivative on the larger compact domain. -/
theorem full_diameter (hc : 0 < c) (hb : 0 < b) (a : ℝ) (u : V)
    (ha : |a| ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Phase V → H) (hf : IntegrableOn (fun x => ‖f x‖^2) (omega V c b 3) μ)
    (hbound : (∫ x in omega V c b 3, ‖f x‖^2 ∂μ) ≤ B^2)
    (F : ℂ → closedOmega V c b (33/16) → H)
    (he : ∀ y : ℝ, |y| ≤ c/8 → ∀ x : closedOmega V c b (33/16),
      ‖F y x‖ ≤ ‖f (x.val + (shift (y*a) (y • u),0))‖) :
    ∀ z ∈ closedBall (0:ℂ) (c/8), z.im = 0 →
      (∫ x : closedOmega V c b (33/16), ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤ B^2 :=
  diameter μ (compact_full c b _) f hf hbound (fun y => (shift (y*a) (y • u),0))
    (fun y hy => shift_full hc hb _ ((shift_dir a u ha hu y).trans hy)) F he

/-- Diameter estimate on the cutoff transition. It uses only the
integral over the outer collar, uniformly down to b=δA arbitrarily small. -/
theorem collar_diameter (hc : 0 < c) (hb : 0 < b) (a : ℝ) (u : V)
    (ha : |a| ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Phase V → H) (hf : IntegrableOn (fun x => ‖f x‖^2) (outer V c b) μ)
    (hbound : (∫ x in outer V c b, ‖f x‖^2 ∂μ) ≤ B^2)
    (F : ℂ → collar V c b → H)
    (he : ∀ y : ℝ, |y| ≤ c/8 → ∀ x : collar V c b,
      ‖F y x‖ ≤ ‖f (x.val + (shift (y*a) (y • u),0))‖) :
    ∀ z ∈ closedBall (0:ℂ) (c/8), z.im = 0 →
      (∫ x : collar V c b, ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤ B^2 :=
  diameter μ (compact_collar c b) f hf hbound (fun y => (shift (y*a) (y • u),0))
    (fun y hy => shift_collar hc hb _ ((shift_dir a u ha hu y).trans hy)) F he

end Diameters
section Application
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {c b B t h d K : ℝ}

/-- The unpenalized real integral on Q_{6c} and a pointwise complex bound
give the first slice estimate on the closed Q_t. -/
theorem slice (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (hc : 0 < c) (ht : t ≤ 3*c) (u : V) (hu : ‖u‖ ≤ 1)
    (f : Coord V → H) (hf : IntegrableOn (fun x => ‖f x‖^2) (Q V (6*c)) μ)
    (hbound : (∫ x in Q V (6*c), ‖f x‖^2 ∂μ) ≤ B^2)
    {F G : ℂ → C(↥(closedQ V t),H)} {U : Set ℂ} (hU : IsOpen U)
    (hr : closedBall 0 c ⊆ U) (hh : 0 < h) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hF : ∀ z ∈ U, ∀ x, HasDerivAt (fun v => F v x) (G z x) z)
    (hG : ContinuousOn (fun p : ℂ × ↥(closedQ V t) => G p.1 p.2) (U ×ˢ univ))
    (he : ∀ y : ℝ, |y| ≤ c → ∀ x : closedQ V t, F y x = f (x.val + shift 0 (y • u)))
    (hK : K^2 * μ.real (closedQ V t) ≤ (B * Real.exp (d/h))^2)
    (hbig : ∀ z ∈ closedBall (0:ℂ) c, ∀ x, ‖F z x‖ ≤ K)
    {z : ℂ} (hz : z ∈ closedBall (0:ℂ) c) :
    (∫ x : closedQ V t, ‖F z x‖^2 ∂(μ.comap Subtype.val)) ≤
      B^2 * Real.exp ((6*d/c) * (‖z‖/h)) := by
  letI : CompactSpace ↥(closedQ V t) := isCompact_iff_compactSpace.mp (compact_Q t)
  letI := subvolume (s := closedQ V t) μ (compact_Q t)
  exact Translate.propagation (μ.comap Subtype.val) (F := F) (G := G) hc hh hd hB hU hr hF hG
    (real_diameter μ hc ht u hu f hf hbound (fun z x => F z x) he)
    (complex_bound μ (compact_Q t) (fun z x => F z x) hK hbig) hz

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing R] [Algebra ℂ R]
  {M : R →ₐ[ℂ] Module.End ℂ E} {Q₀ : Cutoff.Op E} {T : Curvature.Diff M}
  {v : E} {n : ℕ}

/-- Produce the actual window used by Directions.normalized, on the
compact auxiliary collar with its induced measure. The required real
bound concerns only the unshifted function on the outer collar. -/
def collar_window (μ : Measure (Phase V)) [μ.IsAddHaarMeasure]
    (hc : 0 < c) (hb : 0 < b) (a : ℝ) (u : V)
    (ha : |a| ≤ 1) (hu : ‖u‖ ≤ 1)
    (f : Phase V → H) (hf : IntegrableOn (fun x => ‖f x‖^2) (outer V c b) μ)
    (hbound : (∫ x in outer V c b, ‖f x‖^2 ∂μ) ≤ B^2)
    (F : ℕ → ℂ → C(↥(collar V c b),H)) {U : Set ℂ} (hU : IsOpen U)
    (hr : closedBall 0 (c/8) ⊆ U) (hh : 0 < h) (hB : 0 ≤ B)
    (hF : ∀ i ≤ n, ∀ z ∈ U, ∀ x, HasDerivAt (fun l => F i l x) (F (i+1) z x) z)
    (hG : ∀ i ≤ n, ContinuousOn (fun p : ℂ × ↥(collar V c b) => F (i+1) p.1 p.2) (U ×ˢ univ))
    (he : ∀ y : ℝ, |y| ≤ c/8 → ∀ x : collar V c b,
      ‖F 0 y x‖ ≤ ‖f (x.val + (shift (y*a) (y • u),0))‖)
    (hK : K^2 * μ.real (collar V c b) ≤ (B * Real.exp (d/h))^2)
    (hbig : ∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x, ‖F 0 z x‖ ≤ K)
    (eqn : ∀ i ≤ n, ‖Q₀ ((Cutoff.D T h ^ i) v)‖ ^ 2 =
      (h^i)^2 * (∫ x : collar V c b, ‖F i 0 x‖^2 ∂(μ.comap Subtype.val))) :
    Residual.Window (Lp H 2 (μ.comap (Subtype.val : collar V c b → Phase V)))
      Q₀ T v n h (c/8) d B := by
  letI : CompactSpace ↥(collar V c b) := isCompact_iff_compactSpace.mp (compact_collar c b)
  letI := subvolume (s := collar V c b) μ (compact_collar c b)
  exact Link.of_integrals (μ.comap Subtype.val) F hU hr (by positivity) hh hB hF hG
    (collar_diameter μ hc hb a u ha hu f hf hbound (fun z x => F 0 z x) he)
    (complex_bound μ (compact_collar c b) (fun z x => F 0 z x) hK hbig) eqn

end Application
end
end OnePatch.Boxes
