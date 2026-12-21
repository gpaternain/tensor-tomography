import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set MeasureTheory Topology
open scoped ContDiff

/-!
# Local uniqueness for transport in a flow box

The primitive integrates translates of a test along a fixed segment.
All integrations are ordinary Bochner integrals. The tests are genuinely
smooth with compact support in the tube, including in the transverse
variables. The argument only uses additivity of a distribution on tests.
-/
namespace OnePatch.Transport
noncomputable section

section Integration
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Integrate along a segment, fixing the length and varying its origin. -/
def primitive (e : E) (a : ℝ) (f : E → W) (x : E) :=
  ∫ r in Ioc (0:ℝ) a, f (x + r • e)

theorem primitive_hasFDerivAt {f : E → W} (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (e : E) (a : ℝ) (x : E) :
    HasFDerivAt (primitive e a f) (primitive e a (fderiv ℝ f) x) x := by
  have hd := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := hd.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  let p (y : E) (r : ℝ) := y + r • e
  have hp (y : E) : Continuous (p y) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y r => f (p y r)) (F' := fun y r => fderiv ℝ f (p y r))
    (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun y => (hs.continuous.comp (hp y)).aestronglyMeasurable)
    (hs.continuous.comp (hp x)).integrableOn_Ioc
    (hd.2.continuous.comp (hp x)).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ => hC _)
    continuous_const.integrableOn_Ioc
    (Eventually.of_forall fun r y _ =>
      (hd.1 (p y r)).hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (r • e)))

private theorem smooth_aux {W : Type (max u v)} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → W} (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (e : E) (a : ℝ) (n : ℕ) : ContDiff ℝ n (primitive e a f) := by
  induction n generalizing W with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (primitive_hasFDerivAt hs hk e a x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (primitive_hasFDerivAt hs hk e a x).differentiableAt,
      fun h => by simp at h, ?_⟩
    have he : fderiv ℝ (primitive e a f) = primitive e a (fderiv ℝ f) :=
      funext fun x => (primitive_hasFDerivAt hs hk e a x).fderiv
    rw [he]
    exact ih (contDiff_infty_iff_fderiv.mp hs).2 (hk.fderiv ℝ)

/-- Smoothness in every variable, via differentiation under the integral
and induction with the operator-valued derivative as new integrand. -/
theorem primitive_smooth {f : E → W} (hs : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (e : E) (a : ℝ) : ContDiff ℝ ∞ (primitive e a f) := by
  apply contDiff_infty_iff_fderiv.mpr
  have he : fderiv ℝ (primitive e a f) = primitive e a (fderiv ℝ f) :=
    funext fun x => (primitive_hasFDerivAt hs hk e a x).fderiv
  refine ⟨fun x => (primitive_hasFDerivAt hs hk e a x).differentiableAt, ?_⟩
  rw [he,contDiff_infty]
  exact smooth_aux (contDiff_infty_iff_fderiv.mp hs).2 (hk.fderiv ℝ) e a

/-- Differentiation in the flow direction gives the translated test
minus the original test. -/
theorem primitive_diff [CompleteSpace W] {f : E → W} (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (e : E) {a : ℝ} (ha : 0 ≤ a) (x : E) :
    fderiv ℝ (primitive e a f) x e = f (x+a • e) - f x := by
  have hd := contDiff_infty_iff_fderiv.mp hs
  have hc : Continuous (fun r : ℝ => fderiv ℝ f (x+r • e)) :=
    hd.2.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h (r : ℝ) : HasDerivAt (fun s : ℝ => f (x+s • e)) (fderiv ℝ f (x+r • e) e) r := by
    have h₁ : HasDerivAt (fun s : ℝ => x + s • e) e r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const e).const_add x
    exact (hd.1 _).hasFDerivAt.comp_hasDerivAt r h₁
  rw [(primitive_hasFDerivAt hs hk e a x).fderiv,primitive,
    ContinuousLinearMap.integral_apply hc.integrableOn_Ioc, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
      ((hc.clm_apply continuous_const).intervalIntegrable _ _)]
  simp

end Integration

section Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V N : Set E} {f g : E → ℂ} {e : E} {a : ℝ}

/-- Smooth with support contained in a compact subset of U. -/
def Test (U : Set E) (f : E → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ K ⊆ U, IsCompact K ∧ ∀ x ∉ K, f x = 0

theorem Test.compact (h : Test U f) : HasCompactSupport f := by
  obtain ⟨_,_,_,hc,hz⟩ := h
  exact HasCompactSupport.intro hc hz

theorem Test.mono (h : Test V f) (hv : V ⊆ U) : Test U f := by
  obtain ⟨hs,K,hk,hc,hz⟩ := h
  exact ⟨hs,K,hk.trans hv,hc,hz⟩

theorem Test.zero (h : Test U f) {x : E} (hx : x ∉ U) : f x = 0 := by
  obtain ⟨_,_,hk,_,hz⟩ := h
  exact hz _ fun h' => hx (hk h')

theorem Test.mul (h : Test U f) (hg : ContDiff ℝ ∞ g) :
    Test U (fun x => g x * f x) := by
  obtain ⟨hs,K,hk,hc,hz⟩ := h
  exact ⟨hg.mul hs,K,hk,hc,fun x hx => by simp only [hz x hx,mul_zero]⟩

theorem Test.translate (h : Test V f) (hmove : ∀ x ∈ V, x-a • e ∈ N) :
    Test N (fun x => f (x+a • e)) := by
  obtain ⟨hs,K,hk,hc,hz⟩ := h
  have ht : ContDiff ℝ ∞ (fun x => x + a • e) := contDiff_id.add contDiff_const
  refine ⟨hs.comp ht,(fun x => x - a • e) '' K, ?_,
    hc.image (continuous_id.sub continuous_const),?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hmove x (hk hx)
  · intro x hx
    exact hz _ fun h' => hx ⟨_,h',add_sub_cancel_right _ _⟩

theorem Test.integrate (h : Test V f)
    (hmove : ∀ x ∈ V, ∀ r ∈ Icc (0:ℝ) a, x-r • e ∈ U) :
    Test U (primitive e a f) := by
  refine ⟨primitive_smooth h.1 h.compact e a,?_⟩
  obtain ⟨_,K,hk,hc,hz⟩ := h
  let P (p : E × ℝ) := p.1 - p.2 • e
  have hp : Continuous P := continuous_fst.sub (continuous_snd.smul continuous_const)
  refine ⟨P '' (K ×ˢ Icc 0 a),?_,(hc.prod isCompact_Icc).image hp,?_⟩
  · rintro _ ⟨⟨x,r⟩,⟨hx,hr⟩,rfl⟩
    exact hmove x (hk hx) r hr
  · intro x hx
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    exact hz _ fun h' => hx ⟨(x+r • e,r),⟨h',hr.1.le,hr.2⟩,add_sub_cancel_right _ _⟩

/-- The distribution is evaluated only on compact smooth tests.
No continuity in the test topology is required for uniqueness. -/
def Vanishes (L : (E → ℂ) → ℂ) (U : Set E) := ∀ f, Test U f → L f = 0

/-- In straightened coordinates, c includes any contribution of the
choice of density. The sign here is the one on the test function. -/
structure Weak (L : (E → ℂ) → ℂ) (U : Set E) (e : E) (c : E → ℂ) : Prop where
  sub : ∀ f g, Test U f → Test U g → L (f-g) = L f - L g
  equation : ∀ f, Test U f → L (fun x => fderiv ℝ f x e + c x * f x) = 0

variable {L : (E → ℂ) → ℂ} {c P : E → ℂ}

/-- Propagate through any translation tube. P is a logarithm of the
integrating factor. Its differential is prescribed only inside U. -/
theorem Weak.propagate (h : Weak L U e c) (hP : ContDiff ℝ ∞ P)
    (hd : ∀ x ∈ U, fderiv ℝ P x e = -c x)
    (ha : 0 ≤ a) (hmove : ∀ x ∈ V, ∀ r ∈ Icc (0:ℝ) a, x-r • e ∈ U)
    (hback : ∀ x ∈ V, x-a • e ∈ N) (hz : Vanishes L (U ∩ N)) :
    Vanishes L V := by
  intro φ hφ
  have hv : V ⊆ U := fun x hx => by simpa using hmove x hx 0 ⟨le_rfl,ha⟩
  let f (x : E) := Complex.exp (-P x) * φ x
  have hf : Test V f := hφ.mul hP.neg.cexp
  let J := primitive e a f
  have hj : Test U J := hf.integrate hmove
  let g (x : E) := Complex.exp (P x) * f (x+a • e)
  have hg : Test (U ∩ N) g :=
    (hf.translate (N := U ∩ N) (a := a) (e := e) (fun x hx => ⟨hmove x hx a ⟨ha,le_rfl⟩,hback x hx⟩)).mul hP.cexp
  have hL := h.equation _ (hj.mul hP.cexp)
  have he : (fun x => fderiv ℝ (fun y => Complex.exp (P y) * J y) x e +
      c x * (Complex.exp (P x) * J x)) = g-φ := by
    funext x
    have hp := (contDiff_infty_iff_fderiv.mp hP).1 x
    have hj' := (contDiff_infty_iff_fderiv.mp hj.1).1 x
    rw [fderiv_mul hp.cexp hj', hp.hasFDerivAt.cexp.fderiv]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul,Pi.sub_apply]
    have hc : J x * (fderiv ℝ P x e + c x) = 0 := by
      by_cases hx : x ∈ U
      · rw [hd x hx,neg_add_cancel,mul_zero]
      · rw [hj.zero hx,zero_mul]
    have hh : fderiv ℝ J x e = f (x+a • e) - f x :=
      primitive_diff hf.1 hf.compact e ha x
    have hi : Complex.exp (P x) * f x = φ x := by
      unfold f
      rw [← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
    rw [hh]
    unfold g
    linear_combination Complex.exp (P x) * hc - hi
  rw [he,h.sub _ _ (hg.mono inter_subset_left) (hφ.mono hv),hz _ hg,zero_sub,neg_eq_zero] at hL
  exact hL

/-- Constant coefficient principal part, with zero lower order term. -/
theorem Weak.flat (h : Weak L U e 0)
    (ha : 0 ≤ a) (hmove : ∀ x ∈ V, ∀ r ∈ Icc (0:ℝ) a, x-r • e ∈ U)
    (hback : ∀ x ∈ V, x-a • e ∈ N) (hz : Vanishes L (U ∩ N)) :
    Vanishes L V :=
  h.propagate (P := fun _ => 0) contDiff_const (fun _ _ => by simp) ha hmove hback hz

/-- A compactly extended coefficient has an explicit logarithmic
integrating factor if a sufficiently long forward shift leaves its support. -/
theorem Weak.with_factor (h : Weak L U e c) (hc : ContDiff ℝ ∞ c)
    (hk : HasCompactSupport c) {b : ℝ} (hb : 0 ≤ b)
    (hexit : ∀ x ∈ U, c (x+b • e) = 0)
    (ha : 0 ≤ a) (hmove : ∀ x ∈ V, ∀ r ∈ Icc (0:ℝ) a, x-r • e ∈ U)
    (hback : ∀ x ∈ V, x-a • e ∈ N) (hz : Vanishes L (U ∩ N)) :
    Vanishes L V := by
  apply h.propagate (primitive_smooth hc hk e b) _ ha hmove hback hz
  intro x hx
  rw [primitive_diff hc hk e hb,hexit x hx,zero_sub]

end Flow

section Strip
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : (ℝ × Y → ℂ) → ℂ} {c : ℝ × Y → ℂ} {r : ℝ} {B : Set Y}

/-- Straight flow box in the time variable s and the transverse variables. -/
def strip (r : ℝ) (B : Set Y) := Ioo (-r) r ×ˢ B

/-- A compactly supported smooth extension of the lower order
coefficient suffices. Translates by 2r of the smaller strip fit inside
the original strip and reach the negative side. -/
theorem Weak.strip_zero (hr : 0 < r) (h : Weak L (strip (3*r) B) (1,0) c)
    (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hz : Vanishes L (strip (3*r) B ∩ {p | p.1 < 0})) :
    Vanishes L (strip r B) := by
  obtain ⟨C,hC⟩ := hk.isCompact.exists_bound_of_continuousOn
    (continuous_fst (X := ℝ) (Y := Y)).continuousOn
  apply h.with_factor hc hk (b := |C|+3*r) (by linarith [abs_nonneg C]) _
    (a := 2*r) (by linarith) _ _ hz
  · intro x hx
    apply Classical.byContradiction
    intro hn
    have hh := hC _ (subset_tsupport c hn)
    simp only [Real.norm_eq_abs,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one] at hh
    linarith [(abs_le.mp hh).2,hx.1.1,le_abs_self C]
  · rintro ⟨x,y⟩ ⟨⟨hl,hu⟩,hy⟩ t ⟨ht,ht'⟩
    change -r < x at hl
    change x < r at hu
    simp only [strip,mem_prod,mem_Ioo,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,smul_zero,sub_zero,smul_eq_mul,mul_one]
    exact ⟨⟨by linarith,by linarith⟩,hy⟩
  · intro x hx
    simp only [mem_setOf_eq,Prod.fst_sub,Prod.smul_fst,smul_eq_mul,mul_one]
    linarith [hx.1.2]

end Strip

section Charts
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {V : Set F}
  {f : E → ℂ} {L : (E → ℂ) → ℂ}

theorem Test.deriv_zero (h : Test U f) {x : E} (hx : x ∉ U) :
    fderiv ℝ f x = 0 := by
  obtain ⟨_,K,hK,hc,hz⟩ := h
  have ht : f =ᶠ[𝓝 x] (0 : E → ℂ) :=
    (hc.isClosed.isOpen_compl.eventually_mem (show x ∈ Kᶜ from fun h' => hx (hK h'))).mono
      fun y hy => hz y hy
  rw [ht.fderiv_eq,fderiv_zero]
  rfl

theorem Test.pull (χ : E ≃ₜ F) (hχ : ContDiff ℝ ∞ χ) {g : F → ℂ}
    (h : Test V g) : Test (χ ⁻¹' V) (g ∘ χ) := by
  obtain ⟨hs,K,hK,hc,hz⟩ := h
  refine ⟨hs.comp hχ,χ.symm '' K,?_,hc.image χ.symm.continuous,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa using hK hx
  · intro x hx
    exact hz _ (fun h' => hx ⟨χ x,h',χ.symm_apply_apply x⟩)

/-- General weak transport in the original coordinates. Here L acts
on scalar tests, so the coefficient b on tests includes divergence.
No Jacobian is required in the pushforward of the functional. -/
structure TransportEquation (L : (E → ℂ) → ℂ) (U : Set E)
    (X : E → E) (b : E → ℂ) : Prop where
  sub : ∀ f g, Test U f → Test U g → L (f-g) = L f - L g
  equation : ∀ f, Test U f → L (fun x => fderiv ℝ f x (X x) + b x * f x) = 0

theorem TransportEquation.straighten {X : E → E} {b : E → ℂ} {e : F} {c : F → ℂ}
    (h : TransportEquation L U X b) (χ : E ≃ₜ F) (hχ : ContDiff ℝ ∞ χ)
    (hsub : χ ⁻¹' V ⊆ U) (hX : ∀ x, χ x ∈ V → fderiv ℝ χ x (X x) = e)
    (hb : ∀ x, χ x ∈ V → b x = c (χ x)) :
    Weak (fun f => L (f ∘ χ)) V e c where
  sub := fun _ _ hf hg => h.sub _ _ ((hf.pull χ hχ).mono hsub) ((hg.pull χ hχ).mono hsub)
  equation := by
    intro g hg
    have hh := h.equation _ ((hg.pull χ hχ).mono hsub)
    convert hh using 2
    funext x
    dsimp only [Function.comp_apply]
    rw [fderiv_comp x ((contDiff_infty_iff_fderiv.mp hg.1).1 _)
      ((contDiff_infty_iff_fderiv.mp hχ).1 _),ContinuousLinearMap.comp_apply]
    by_cases hx : χ x ∈ V
    · rw [hX _ hx,hb _ hx]
    · simp only [hg.deriv_zero hx,hg.zero hx,ContinuousLinearMap.zero_apply,mul_zero]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A globally extended change of coordinates is used only on tests in
the box. The differential identities are required just there. -/
theorem TransportEquation.box {X : E → E} {b : E → ℂ} {c : ℝ × Y → ℂ}
    {r : ℝ} {B : Set Y} (h : TransportEquation L U X b)
    (χ : E ≃ₜ (ℝ × Y)) (hχ : ContDiff ℝ ∞ χ) (hi : ContDiff ℝ ∞ χ.symm)
    (hr : 0 < r) (hsub : χ ⁻¹' strip (3*r) B ⊆ U)
    (hX : ∀ x, χ x ∈ strip (3*r) B → fderiv ℝ χ x (X x) = (1,0))
    (hb : ∀ x, χ x ∈ strip (3*r) B → b x = c (χ x))
    (hc : ContDiff ℝ ∞ c) (hk : HasCompactSupport c)
    (hz : Vanishes L (U ∩ {x | (χ x).1 < 0})) :
    Vanishes L (χ ⁻¹' strip r B) := by
  have h' := h.straighten χ hχ hsub hX hb
  have h0 : Vanishes (fun g => L (g ∘ χ)) (strip (3*r) B ∩ {x | x.1 < 0}) := by
    intro g hg
    exact hz _ ((hg.pull χ hχ).mono fun x hx => ⟨hsub hx.1,hx.2⟩)
  intro g hg
  have hh : Test (strip r B) (g ∘ χ.symm) :=
    (hg.pull χ.symm hi).mono (by
      intro x hx
      change χ (χ.symm x) ∈ strip r B at hx
      rwa [χ.apply_symm_apply] at hx)
  have hres := h'.strip_zero hr hc hk h0 _ hh
  have heq : (g ∘ χ.symm) ∘ χ = g := by funext x; simp
  rwa [heq] at hres

end Charts

section Support
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Complement of the support defined by testing on neighborhoods. -/
def Off (L : (E → ℂ) → ℂ) : Set E :=
  {x | ∃ U, IsOpen U ∧ x ∈ U ∧ Vanishes L U}

theorem off_open (L : (E → ℂ) → ℂ) : IsOpen (Off L) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U,ho,hx,hz⟩
  exact ⟨U,fun _ hy => ⟨U,ho,hy,hz⟩,ho,hx⟩

/-- Hypotheses supplied by a smooth flow chart. X has unit speed in the
time coordinate. The sign of this coordinate identifies the given side. -/
structure Box (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set E) (X : E → E) (b : E → ℂ) (s : E → ℝ) (p : E) where
  χ : E ≃ₜ (ℝ × Y)
  smooth : ContDiff ℝ ∞ χ
  inverse : ContDiff ℝ ∞ χ.symm
  r : ℝ
  B : Set Y
  radius : 0 < r
  transverse : IsOpen B
  centre : χ p ∈ strip r B
  inside : χ ⁻¹' strip (3*r) B ⊆ U
  flow : ∀ x, χ x ∈ strip (3*r) B → fderiv ℝ χ x (X x) = (1,0)
  side : ∀ x, χ x ∈ strip (3*r) B → (χ x).1 = s x
  c : ℝ × Y → ℂ
  agrees : ∀ x, χ x ∈ strip (3*r) B → b x = c (χ x)
  coefficient : ContDiff ℝ ∞ c
  compact : HasCompactSupport c

theorem Box.off {U : Set E} {X : E → E} {b : E → ℂ} {s : E → ℝ} {p : E}
    {L : (E → ℂ) → ℂ} (d : Box Y U X b s p) (h : TransportEquation L U X b)
    (hz : Vanishes L (U ∩ {x | s x < 0})) : p ∈ Off L := by
  let V := d.χ ⁻¹' strip (3*d.r) d.B
  have h' : TransportEquation L V X b :=
    ⟨fun _ _ hf hg => h.sub _ _ (hf.mono d.inside) (hg.mono d.inside),
      fun _ hf => h.equation _ (hf.mono d.inside)⟩
  have hside : Vanishes L (V ∩ {x | (d.χ x).1 < 0}) := by
    intro g hg
    apply hz _ (hg.mono ?_)
    intro x hx
    exact ⟨d.inside hx.1,(d.side x hx.1).symm.trans_lt (hx.2 : (d.χ x).1 < 0)⟩
  exact ⟨d.χ ⁻¹' strip d.r d.B,(isOpen_Ioo.prod d.transverse).preimage d.χ.continuous,
    d.centre,h'.box d.χ d.smooth d.inverse d.radius (Subset.rfl) d.flow d.agrees
      d.coefficient d.compact hside⟩

/-- Compactness of the slope interval turns the separate flow boxes
into absence of support on one common base patch for every real slope. -/
theorem common_patch {U : Set (E × ℝ)} {X : E × ℝ → E × ℝ}
    {b : E × ℝ → ℂ} {s : E × ℝ → ℝ} {L : (E × ℝ → ℂ) → ℂ}
    (h : TransportEquation L U X b) (hz : Vanishes L (U ∩ {x | s x < 0}))
    {p : E} {T : ℝ} {O : Set E} (ho : IsOpen O) (hp : p ∈ O)
    (htail : ∀ x ∈ O, ∀ t ∉ Icc (-T) T, (x,t) ∈ Off L)
    (hbox : ∀ t ∈ Icc (-T) T, Nonempty (Box Y U X b s (p,t))) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ V ×ˢ (univ : Set ℝ) ⊆ Off L := by
  have hh : ({p} : Set E) ×ˢ Icc (-T) T ⊆ Off L := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have he : x = p := hx
    subst x
    exact (hbox t ht).some.off h hz
  obtain ⟨A,B,hA,_,hpa,htb,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (off_open L) hh
  refine ⟨A ∩ O,hA.inter ho,⟨hpa (mem_singleton _),hp⟩,inter_subset_right,?_⟩
  rintro ⟨x,t⟩ ⟨⟨hx,ho'⟩,_⟩
  by_cases ht : t ∈ Icc (-T) T
  · exact hsub ⟨hx,htb ht⟩
  · exact htail _ ho' _ ht

end Support
end
end OnePatch.Transport

#print axioms OnePatch.Transport.primitive_diff
#print axioms OnePatch.Transport.Weak.strip_zero
#print axioms OnePatch.Transport.TransportEquation.box
#print axioms OnePatch.Transport.common_patch
