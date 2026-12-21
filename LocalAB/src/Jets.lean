import Cutoff

/-!
Move the exponential weight through the cutoff estimates from Cutoff.lean.
W is the multiplication operator e^{−Lφ}, Q is multiplication by an
auxiliary cutoff equal to one on all cutoff transitions. On the right
we need only radial powers of the weighted input and of its Y and U
derivatives on that collar. No derivative hits Q in this argument.
-/

namespace OnePatch.Cutoff
open Curvature Complex
noncomputable section
variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h B C K : ℝ} {T X : Diff M} {v w : E} {a χ : R} {n : ℕ}
    {Q W : Op E}

/-- The jets controlled by the strip argument. -/
def Control (Q : Op E) (T : Diff M) (h : ℝ) (v : E) (n : ℕ) (B : ℝ) :=
  ∀ i ≤ n, ‖Q ((D T h ^ i) v)‖ ≤ B

theorem Control.lower (p : Control Q T h v n B) {i : ℕ} (hi : i ≤ n) :
    Control Q T h v i B := fun k hk => p k (hk.trans hi)

/-- a=−iA ∂_Xφ for W=e^{−Lφ}. Only unscaled radial derivatives of a
are required. For X=∂_u,∂_Y,∂_r the Gaussian has no contribution. -/
structure Shift (Q W : Op E) (T X : Diff M) (h C : ℝ) : Prop where
  pos : 0 ≤ C
  coeff : ∃ a : R, (∀ v, W (D X h v) = D X h (W v) + M a (W v)) ∧
    ∀ i ≤ 3, Mult (M := M) Q ((T.d ^ i) a) C

theorem shift_exp {b : R} {L A : ℂ}
    (he : X.d b = -L • (a*b)) (hL : (h : ℂ)*L = A)
    (hc : 0 ≤ C)
    (hp : ∀ i ≤ 3, Mult (M := M) Q ((T.d ^ i) ((-I*A) • a)) C) :
    Shift Q (M b) T X h C := by
  refine ⟨hc,(-I*A) • a,?_,hp⟩
  intro v
  rw [product,he,map_smul,map_mul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
    Module.End.mul_apply,smul_smul,← hL]
  module

theorem Shift.step (p : Shift Q W T X h C) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hb : 0 ≤ B) (hn : n ≤ 3)
    (pv : Control Q T h (W w) n B) (px : Control Q T h (D X h (W w)) n B) :
    Control Q T h (W (D X h w)) n ((1 + 8*C) * B) := by
  obtain ⟨hc,a,he,hc'⟩ := p
  intro i hi
  have hd : Jets Q T h a (W w) i (C * B) := by
    intro l j hlj
    exact (hc' _ (by omega) _).trans (mul_le_mul_of_nonneg_left (pv _ (by omega)) hc)
  rw [he,map_add,map_add]
  apply (norm_add_le _ _).trans
  have h2 : (2:ℝ)^i ≤ 8 := by
    have hm : i ≤ 3 := hi.trans hn
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans_eq (by norm_num)
  have h₁ := (hd.product hh ht).trans (mul_le_mul_of_nonneg_right h2 (mul_nonneg hc hb))
  exact (add_le_add (px i hi) h₁).trans_eq (by ring)

theorem Shift.raw (p : Shift Q W T T h C) (hh : 0 ≤ h) (ht : h ≤ 1)
    (hb : 0 ≤ B) (hn : n ≤ 3) (pv : Control Q T h (W w) n B) :
    ‖Q (W ((D T h ^ n) w))‖ ≤ (1+8*C)^n * B := by
  have hc := p.pos
  induction n generalizing w B with
  | zero => simpa using pv 0 le_rfl
  | succ n ih =>
    have px : Control Q T h (D T h (W w)) n B := by
      intro i hi
      simpa only [pow_succ,Module.End.mul_apply] using
        pv (i+1) (Nat.succ_le_succ hi)
    have ph := p.step hh ht hb (show n ≤ 3 by omega) (pv.lower (Nat.le_succ n)) px
    rw [pow_succ,Module.End.mul_apply,pow_succ,mul_assoc]
    exact ih (by positivity) (by omega) ph

/-- The derivative of the cutoff has support in the chosen collar.
The global norm after multiplication is controlled by the local norm. -/
def Cut (Q : Op E) (T X : Diff M) (χ : R) (K : ℝ) :=
    ∀ i ≤ 3, ∀ v, ‖M ((T.d ^ i) (X.d χ)) v‖ ≤ K * ‖Q v‖

theorem weighted_jets (pc : Cut Q T X χ K)
    (p : Shift Q W T T h C) (hw : ∀ a, Commute W (M a))
    (hh : 0 ≤ h) (ht : h ≤ 1) (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hn : n ≤ 3) (pv : Control Q T h (W w) n ((1+8*C)*B)) :
    Jets W T h (X.d χ) w n (K * ((1+8*C)^4 * B)) := by
  have hc := p.pos
  intro i j hij
  rw [show W _ = _ from LinearMap.congr_fun (hw ((T.d ^ i) (X.d χ))).eq ((D T h ^ j) w)]
  apply (pc i (by omega) _).trans
  apply mul_le_mul_of_nonneg_left _ hk
  apply (p.raw hh ht (by positivity : 0 ≤ (1+8*C)*B) (show j ≤ 3 by omega)
    (pv.lower (by omega))).trans
  rw [← mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hb


namespace Spray
variable {ι : Type*} [Fintype ι] (s : Spray ι M)

/-- The spray gives first derivatives of χ in the indicated real
directions. None come from differentiating a scaled β cutoff. -/
structure Supports (Q : Op E) (χ : R) (K : ℝ) : Prop where
  pos : 0 ≤ K
  S : Cut Q s.T s.S χ K
  Z : ∀ i, Cut Q s.T (s.Z i) χ K
  T : Cut Q s.T s.T χ K
  Y : Cut Q s.T s.Y χ K
  U : ∀ i, Cut Q s.T (s.U i) χ K

structure Weight (Q W : Op E) (h C : ℝ) : Prop where
  mult : ∀ a, Commute W (M a)
  T : Shift Q W s.T s.T h C
  Y : Shift Q W s.T s.Y h C
  U : ∀ i, Shift Q W s.T (s.U i) h C

/-- Local norms of derivatives of v=e^{−Lφ}k. -/
structure Local (Q : Op E) (v : E) (h B : ℝ) : Prop where
  pos : 0 ≤ B
  raw : Control Q s.T h v 3 B
  Y : Control Q s.T h (D s.Y h v) 1 B
  U : ∀ i, Control Q s.T h (D (s.U i) h v) 2 B

omit [Fintype ι] in
theorem local_to_collar (hk : s.Supports Q χ K) (pc : s.Weight Q W h C)
    (hb : s.Local Q (W w) h B) (hh : 0 ≤ h) (ht : h ≤ 1) :
    s.Collar W χ h w (K * ((1+8*C)^4 * B)) := by
  have hp := hk.pos
  have hc := pc.T.pos
  have hq := hb.pos
  have raw (X : Diff M) (ha : Cut Q s.T X χ K) (n : ℕ) (hn : n ≤ 3) :
      Jets W s.T h (X.d χ) w n (K * ((1+8*C)^4 * B)) := by
    refine weighted_jets ha pc.T pc.mult hh ht hq hp hn ?_
    intro i hi
    exact (hb.raw i (hi.trans hn)).trans (le_mul_of_one_le_left hq (by linarith))
  have first (X : Diff M) (ha : Cut Q s.T X χ K) :
      ‖W (M (X.d χ) w)‖ ≤ K * ((1+8*C)^4 * B) := by
    simpa using raw X ha 0 (by omega) 0 0 le_rfl
  refine ⟨by positivity, first _ hk.S, fun i => first _ (hk.Z i), raw _ hk.Y 1 (by omega),
    ?_, raw _ hk.T, fun i => fun n hn => raw _ (hk.U i) n (by omega), ?_⟩
  · exact weighted_jets hk.T pc.T pc.mult hh ht hq hp (by omega)
      (pc.Y.step hh ht hq (by omega) (hb.raw.lower (by omega)) hb.Y)
  · intro i n hn
    exact weighted_jets hk.T pc.T pc.mult hh ht hq hp (by omega)
      ((pc.U i).step hh ht hq (by omega) (hb.raw.lower (by omega)) ((hb.U i).lower hn))

variable {C₀ : ℝ}

/-- The equation is needed only where the cutoff is nonzero. -/
theorem local_residual (hk : s.Supports Q χ K) (pc : s.Weight Q W h C)
    (hl : s.Local Q (W w) h B) (hh : 0 ≤ h) (ht : h ≤ 1) (hc : s.Coeff W C₀)
    (hw : M χ (s.operator h w) = 0) :
    ‖W (s.operator h (M χ w))‖ ≤ h * (constant ι C₀ * (K * ((1+8*C)^4 * B))) := by
  have hb := s.local_to_collar hk pc hl hh ht
  suffices p : Cost (M := M) W χ w h (K * ((1+8*C)^4 * B)) (s.operator h) (constant ι C₀) by
    simpa only [Cost,Curvature.comm,LinearMap.sub_apply,Module.End.mul_apply,hw,sub_zero] using p
  unfold operator constant
  refine Cost.add (Cost.add (Cost.add (Cost.add (Cost.add ?_ ?_) ?_) ?_) ?_) ?_
  · exact Cost.base hb.S hh
  · have p := Cost.mixed hb.TY hb.Y hh ht hb.pos
    have he (F : Op E) : Curvature.comm ((-1:ℂ) • F) (M χ) = -Curvature.comm F (M χ) := by
      simp only [neg_smul,one_smul,Curvature.comm,neg_mul,mul_neg]
      abel
    rw [Cost,he,LinearMap.neg_apply,map_neg,norm_neg]
    exact p
  · exact Cost.sum fun i => (Cost.base (hb.Z i) hh).left (hc.b i) hc.pos
  · exact Cost.sum fun j => (Cost.radialTimes (hb.radial _ (by omega)) s.radial hc.radial
      hh ht hb.pos).left (hc.q j) hc.pos
  · exact Cost.sum fun p => (Cost.mixed (hb.TU _ _ (by omega)) (hb.U _ _ (by omega))
      hh ht hb.pos).left (hc.g p) hc.pos
  · exact Cost.sum fun j => (Cost.radial (hb.radial _ (by omega)) hh ht hb.pos).left (hc.c j) hc.pos

end Spray

end
end OnePatch.Cutoff
