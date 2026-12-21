import Perturbation
import Combined

/-!
# Transfer of the model commutator to a perturbed cell

The spray can be supplied as a finite sum of monomials. Cost.pair and
Cost.single give each entry of its commutator with the other terms.
Cost.transport treats the exceptional transverse coefficient without
using D_Z w. The final estimate is in the real pairing of Combined.Cell.
-/

namespace OnePatch.Perturbation
open Curvature Model Complex
open scoped InnerProductSpace
noncomputable section

variable {E R ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h A : ℝ} {T : Diff M} {w : E}

/-- A coefficient times an optional nonradial momentum and a radial power.
The scalar c will bound its coefficient and the required derivatives. -/
structure Term (T : Diff M) (h : ℝ) where
  X : Direction M h
  a : R
  n : ℕ
  c : ℝ
  pos : 0 ≤ c
  radial : Commute X.op (D T h)

namespace Term
variable (p q : Term T h)

def bare := p.X.op * D T h ^ p.n
def op := M p.a * p.bare

/-- Derivative assumptions for an ordered pair of monomials. -/
structure Data (w : E) (B : ℝ) : Prop where
  compatible : Commute p.X.op q.X.op
  radial : Jets T p.a q.n p.c
  own : Bound M (p.X.d p.a) p.c
  cross : Bound M (q.X.d p.a) p.c
  samples : Samples (D T h) (p.X.op w) (p.n + q.n) B

def price (B : ℝ) :=
  (2 + 2 * 2 ^ p.n + 2 * 2 ^ q.n) * p.c * q.c * B ^ 2

theorem estimate {B : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hw : ‖w‖ ≤ B)
    (hp : p.Data q w B) (hq : q.Data p w B) : Cost w h p.op q.op (p.price q B) := by
  exact Cost.pair p.X q.X hh hh' p.pos q.pos hp.compatible p.radial q.radial
    hp.radial hp.own hp.cross hq.radial hq.cross hq.own hw hp.samples
    (by rw [Nat.add_comm]; exact hq.samples)

/-- Strong action estimate for each individual term, e.g. in V_g. -/
theorem action {B : ℝ} (hc : Bound M p.a p.c)
    (hx : Samples (D T h) (p.X.op w) p.n B) : ‖p.op w‖ ≤ p.c * B := by
  unfold op bare
  rw [Module.End.mul_apply, (p.radial.pow_right p.n).eq, Module.End.mul_apply]
  exact (hc _).trans (mul_le_mul_of_nonneg_left (hx _ le_rfl) p.pos)

/-- The bound for [P,D_Z] from one ordinary coefficient derivative and
the available jets. This also applies to the S commutator. -/
theorem derivative (Z : Direction M h) {B : ℝ} (hh : 0 ≤ h)
    (hc : Bound M (Z.d p.a) p.c) (hz : Commute Z.op p.X.op)
    (ht : Commute Z.op (D T h)) (hx : Samples (D T h) (p.X.op w) p.n B) :
    ‖Curvature.comm Z.op p.op w‖ ≤ h * (p.c * B) := by
  apply Cost.strong Z hh p.pos hc (hz.mul_right (ht.pow_right _))
  rw [(p.radial.pow_right p.n).eq, Module.End.mul_apply]
  exact hx _ le_rfl

variable [Fintype ι] [Fintype κ]

theorem estimate_sum (u : ι → Term T h) (v : κ → Term T h)
    {B : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hw : ‖w‖ ≤ B)
    (hp : ∀ i j, (u i).Data (v j) w B) (hq : ∀ j i, (v j).Data (u i) w B) :
    Cost w h (∑ i, (u i).op) (∑ j, (v j).op) (∑ i, ∑ j, (u i).price (v j) B) :=
  Cost.sum fun i => (Cost.sum fun j =>
    ((u i).estimate (v j) hh hh' hw (hp i j) (hq j i)).flip).flip

end Term

/-- The cancellation used for u·D_Z and β·D_Z against longitudinal
perturbations. No bound for Xw occurs. In particular the price has
no inverse power of δ when X is a Z momentum. -/
theorem Cost.transport (X : Direction M h) {F : Op E} {u a : R} {B c d : ℝ}
    (hh : 0 ≤ h) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : Bound M u c)
    (hda : Bound M (X.d a) d) (hxf : Commute X.op F) (huf : Commute (M u) F)
    (hw : ‖w‖ ≤ B) (hf : ‖F w‖ ≤ B) :
    Cost w h (M u * X.op) (M a * F) (c * d * B ^ 2) := by
  have he : Curvature.comm (M u * X.op) (M a * F) =
      M u * Curvature.comm X.op (M a * F) := by
    have he' : M u * (M a * F) = M a * F * M u := by
      rw [← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc, huf.eq, mul_assoc]
    rw [Curvature.comm, Curvature.comm, mul_sub, mul_assoc (M u) X.op,
      ← mul_assoc (M u) (M a * F), he', mul_assoc (M a * F)]
  unfold Cost
  rw [he, Module.End.mul_apply]
  apply (norm_inner_le_norm _ _).trans
  have hB := (norm_nonneg _).trans hw
  have ha := (hu _).trans (mul_le_mul_of_nonneg_left (Cost.strong X hh hd hda hxf hf) hc)
  exact (mul_le_mul ha hw (norm_nonneg _) (by positivity)).trans_eq (by ring)

def plus (U V : Op E) := U + I • V
def minus (U V : Op E) := U - I • V

private theorem UV (U V : Op E) :
    Curvature.comm (minus U V) (plus U V) = (2 * I) • Curvature.comm U V := by
  simp only [plus, minus, Curvature.comm, sub_mul, add_mul, mul_add, mul_sub,
    mul_smul_comm, smul_mul_assoc]
  module

/-- For any perturbations F and G of the real and imaginary parts,
only three commutators remain after subtracting the model. -/
theorem difference (U V F G : Op E) {r s t : ℝ}
    (h₁ : Cost w h U G r) (h₂ : Cost w h F V s) (h₃ : Cost w h F G t) :
    ‖⟪Curvature.comm (minus (U+F) (V+G)) (plus (U+F) (V+G)) w, w⟫_ℂ -
      ⟪Curvature.comm (minus U V) (plus U V) w, w⟫_ℂ‖ ≤ 2 * h * (r+s+t) := by
  have he : Curvature.comm (U+F) (V+G) - Curvature.comm U V =
      Curvature.comm U G + Curvature.comm F V + Curvature.comm F G := by
    simp only [Curvature.comm, add_mul, mul_add]
    abel
  rw [← inner_sub_left, ← LinearMap.sub_apply, UV, UV, ← smul_sub, he,
    LinearMap.smul_apply, inner_smul_left, norm_mul, RCLike.norm_conj,
    norm_mul, norm_I, mul_one, norm_ofNat, LinearMap.add_apply, LinearMap.add_apply,
    inner_add_left, inner_add_left]
  have hab := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have habc := (norm_add_le _ _).trans (add_le_add hab h₃)
  exact (mul_le_mul_of_nonneg_left habc (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

local instance realSpace : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E

def restrict (F : Op E) := F.restrictScalars ℝ

/-- The longitudinal hypothesis used by Combined.Cell, with an explicit
freezing loss 4ε and perturbation loss (r+s+t)/A. -/
theorem cell_form [Fintype ι] (f : Frame ι M) {φ : R}
    (hf : Axial f.Y f.Z φ)
    (hy : ∀ x y, ⟪f.Y.op x, y⟫_ℂ = -⟪x, f.Y.op y⟫_ℂ)
    {ε : ℝ} (hh : 0 < h) (ha : 0 < A)
    (hw : ‖w‖ ≤ 1) (hd : ‖D f.Y h w‖ ≤ 1)
    (hss : ‖M (f.S.d (f.S.d φ)) w - (20 : ℂ) • w‖ ≤ ε)
    (hsr : ‖M (f.S.d (f.T.d φ)) (D f.Y h w) - (8 : ℂ) • D f.Y h w‖ ≤ ε)
    (hrr : ‖M (f.T.d (f.T.d φ)) (D f.Y h w) - (2 : ℂ) • D f.Y h w‖ ≤ ε)
    {F G : Op E} {r s t : ℝ}
    (h₁ : Cost w h (f.U h) G r) (h₂ : Cost w h F (f.V h A φ) s) (h₃ : Cost w h F G t) :
    let P := plus (f.U h + F) (f.V h A φ + G)
    let Ps := minus (f.U h + F) (f.V h A φ + G)
    Closure.Q w (D f.Y h w) - (4*ε + (r+s+t)/A) ≤
      ⟪Transverse.bracket (restrict Ps) (restrict P) w, w⟫_ℝ / (2 * h * A) := by
  have h0 := (abs_le.mp (f.frozen hf hy hh ha hw hd hss hsr hrr)).1
  have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    (difference (f.U h) (f.V h A φ) F G h₁ h₂ h₃))).1
  rw [sub_re] at hb
  have hb' := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ 2 * h * A)
  rw [sub_div, show -(2*h*(r+s+t)) / (2*h*A) = -((r+s+t)/A) by field_simp; ring] at hb'
  let U := f.U h
  let V := f.V h A φ
  change - (4*ε) ≤ (⟪Curvature.comm (minus U V) (plus U V) w, w⟫_ℂ).re / (2*h*A)
    - Closure.Q w (D f.Y h w) at h0
  change Closure.Q w (D f.Y h w) - (4*ε + (r+s+t)/A) ≤
    (⟪Curvature.comm (minus (U+F) (V+G)) (plus (U+F) (V+G)) w,w⟫_ℂ).re / (2*h*A)
  linarith only [h0, hb']

end
end OnePatch.Perturbation

#print axioms OnePatch.Perturbation.Term.estimate_sum
#print axioms OnePatch.Perturbation.Term.derivative
#print axioms OnePatch.Perturbation.Cost.transport
#print axioms OnePatch.Perturbation.cell_form
