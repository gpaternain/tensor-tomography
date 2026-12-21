import CRSpray

/-!
# Constructing a cell from differential operators

The momenta are algebraic operators on a common invariant complex
inner-product space. The norm bound on multiplication by the vector
β uses the Hilbert sum on the input. A separate coefficient bound for
each β component would lose a dimension factor in the main term.
-/
namespace OnePatch.Perturbation
open Curvature Model Complex Transverse
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] realSpace

variable {E R ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Op E}
    {h B A ε δ : ℝ} {T : Diff M} {w : E}

def rotate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : E →ₗᵢ[ℝ] E where
  toFun x := (-I) • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  norm_map' x := by simp [norm_smul]

private theorem scalar_real (a : ℝ) (x : E) : a • x = (a : ℂ) • x :=
  (algebraMap_smul ℂ a x).symm

private theorem rotate_pair (U V : Op E) (w : E) :
    rotate E (restrict (plus U V) w - restrict (minus U V) w) = (2 : ℂ) • V w := by
  change (-I) • ((U + I • V) w - (U - I • V) w) = _
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  match_scalars
  all_goals ring_nf
  all_goals rw [I_sq]
  all_goals ring

/-- The imaginary estimate from the first two derivatives at the center,
the support in the β ball, and the coefficient bounds for the perturbation. -/
theorem imaginary [Fintype ι] [Fintype κ] (s : Frame ι M) (φ : R) (U : Op E)
    (ha : 0 < A)
    (hs : ‖M (s.S.d φ) w - (4 : ℂ) • w‖ ≤ ε)
    (ht : ‖M (s.T.d φ) (D s.Y h w) - (2 : ℂ) • D s.Y h w‖ ≤ ε)
    (hb : ∀ v : ι → E, ‖∑ j, M (s.β j) (v j)‖ ≤ 2 * δ * A * size v)
    (g : κ → Term T h) (hg : Input g w B) :
    let V := s.V h A φ + block g
    ‖rotate E (restrict (plus U V) w - restrict (minus U V) w) -
      (4*A) • (D s.Y h w - (2:ℝ) • w)‖ ≤
    2 * A * (2 * (δ * size (fun j => D (s.Z j) h w)) + (2*ε + mass g B / A)) := by
  let H := M (s.T.d φ) (D s.Y h w) - (2 : ℂ) • D s.Y h w
  let K := M (s.S.d φ) w - (4 : ℂ) • w
  let W := ∑ j, M (s.β j) (D (s.Z j) h w)
  dsimp only
  rw [rotate_pair, scalar_real, scalar_real (2 : ℝ), ofReal_mul, ofReal_ofNat, ofReal_ofNat]
  have he : (2 : ℂ) • (s.V h A φ + block g) w -
      ((4 : ℂ) * A) • (D s.Y h w - (2:ℂ) • w) =
      (2 : ℂ) • ((A : ℂ) • (H - K) + W + block g w) := by
    simp only [H, K, W, Frame.V, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.mul_apply, LinearMap.sum_apply]
    module
  rw [he, norm_smul, norm_ofNat]
  have h₁ : ‖(A : ℂ) • (H - K)‖ ≤ A * (ε + ε) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ht hs)) ha.le
  have h₂ := (norm_add_le _ _).trans (add_le_add h₁ (hb (fun j => D (s.Z j) h w)))
  have h₃ := (norm_add_le _ _).trans (add_le_add h₂ hg.action)
  apply (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  field_simp
  ring

theorem real_adj {F G : Op E} (h : ∀ x y, ⟪x, G y⟫_ℂ = ⟪F x, y⟫_ℂ) :
    Adj (restrict F) (restrict G) := by
  intro x y
  exact congrArg Complex.re (h x y)

theorem pair_adj {U V : Op E} (hu : Sym U) (hv : Sym V) :
    Adj (restrict (plus U V)) (restrict (minus U V)) := by
  apply real_adj
  intro x y
  simp only [plus, minus, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_I, hu x y, hv x y]
  ring

/- A common jet constant B for every pair can cost an unwanted inverse
power of δ. This alternative allows separate jet bounds for each pair,
and the transport cancellation when a transverse momentum hits only a
longitudinal coefficient. There is no constructor taking a Cost bound. -/
inductive Estimate (w : E) (h : ℝ) : Op E → Op E → ℝ → Prop where
  | commute {X Y : Op E} (hc : Commute X Y) : Estimate w h X Y 0
  | single (X : Direction M h) {a : R} {F : Op E} {c B : ℝ}
      (hc : 0 ≤ c) (hd : Bound M (X.d a) c) (hxf : Commute X.op F) (hw : ‖w‖ ≤ B)
      (hf : ‖F w‖ ≤ B) : Estimate w h X.op (M a * F) (c * B ^ 2)
  | term (p q : Term T h) {B : ℝ} (hw : ‖w‖ ≤ B)
      (hp : p.Data q w B) (hq : q.Data p w B) : Estimate w h p.op q.op (p.price q B)
  | transport (X : Direction M h) {F : Op E} {u a : R} {B c d : ℝ}
      (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : Bound M u c)
      (hda : Bound M (X.d a) d) (hxf : Commute X.op F) (huf : Commute (M u) F)
      (hw : ‖w‖ ≤ B) (hf : ‖F w‖ ≤ B) :
      Estimate w h (M u * X.op) (M a * F) (c * d * B ^ 2)
  | flip {X Y : Op E} {r : ℝ} (p : Estimate w h X Y r) : Estimate w h Y X r
  | add {X Y Z : Op E} {r t : ℝ} (p : Estimate w h X Z r) (q : Estimate w h Y Z t) :
      Estimate w h (X+Y) Z (r+t)
  | sum {n : ℕ} {X : Fin n → Op E} {Y : Op E} {r : Fin n → ℝ}
      (p : ∀ i, Estimate w h (X i) Y (r i)) : Estimate w h (∑ i, X i) Y (∑ i, r i)

theorem Estimate.sound {X Y : Op E} {r : ℝ} (p : Estimate (T := T) w h X Y r)
    (hh : 0 ≤ h) (hh' : h ≤ 1) : Cost w h X Y r := by
  induction p with
  | commute hc => simp [Cost, Curvature.comm, hc.eq]
  | single X hc hd hxf hw hf => exact Cost.single X hh hc hd hxf hw hf
  | term p q hw hp hq => exact p.estimate q hh hh' hw hp hq
  | transport X hc hd hu hda hxf huf hw hf =>
    exact Cost.transport X hh hc hd hu hda hxf huf hw hf
  | flip _ ih => exact ih.flip
  | add _ _ a b => exact a.add b
  | sum _ ih => exact Cost.sum ih

variable {α β γ ν : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [Fintype ν]

/-- Data remaining at the interface with coefficient estimates and
localization. The index types correspond to the two unperturbed blocks,
the two perturbation blocks, and the normal-order remainder of the adjoint.
The nonadjoint is written as a single block after removing D_S. -/
structure OperatorData (s : Frame ι M) (a : Coordinates ι M)
    (α β γ κ ν ξ : Type*) [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
    [Fintype ν] [Fintype ξ] (C δ q : ℝ) where
  h : ℝ
  A : ℝ
  w : E
  e : ℝ
  ε : ℝ
  B : ℝ
  /-- The jet constant for the full P can grow as δ decreases. -/
  BZ : ℝ
  ρ : ℝ
  φ : R
  φ₀ : R
  W : R
  S : Direction M h
  Z : ι → Direction M h
  u : α → Term s.T h
  v : β → Term s.T h
  f : γ → Term s.T h
  g : κ → Term s.T h
  z : ν → Term s.T h
  y : ξ → Term s.T h
  b : ι → R
  gaussian : ι → R
  d : ι → ν → ℝ
  hh : 0 < h
  hmax : h ≤ 1
  ha : 0 < A
  he : 0 ≤ e
  small : e ≤ 1 / 200
  hc : 0 ≤ C
  hd : 0 < δ
  hdq : δ ≤ q
  hq : q ≤ 1 / 100
  axial : Axial s.Y s.Z φ
  pluri : a.Pluriharmonic φ₀
  weight : W = a.weight q δ A φ₀
  split : ∀ k, (A : ℂ) • (a.bar k).d W = b k + gaussian k
  zMom : ∀ j, (Z j).op = D (s.Z j) h
  sMom : S.op = D s.S h
  modelU : s.U h = S.op + block u
  modelV : s.V h A φ = block v
  normalP : plus (s.U h + block f) (s.V h A φ + block g) = S.op + block y
  normalPs : minus (s.U h + block f) (s.V h A φ + block g) = S.op + block z + zPart a Z
  symmetricU : Sym (s.U h + block f)
  symmetricV : Sym (s.V h A φ + block g)
  skewY : ∀ x y, ⟪s.Y.op x, y⟫_ℂ = -⟪x, s.Y.op y⟫_ℂ
  skewU : ∀ k x y, ⟪x, (a.U k).op y⟫_ℂ = -⟪(a.U k).op x, y⟫_ℂ
  skewV : ∀ k x y, ⟪x, (a.V k).op y⟫_ℂ = -⟪(a.V k).op x, y⟫_ℂ
  realU : ∀ k, Sym (M ((a.U k).d W))
  realV : ∀ k, Sym (M ((a.V k).d W))
  norm : ‖w‖ + ‖D s.Y h w‖ + δ * size (fun j => (Z j).op w) = 1
  input : ‖w‖ ≤ B
  beta : ∀ v : ι → E, ‖∑ j, M (s.β j) (v j)‖ ≤ 2 * δ * A * size v
  ss : ‖M (s.S.d (s.S.d φ)) w - (20 : ℂ) • w‖ ≤ ε
  sr : ‖M (s.S.d (s.T.d φ)) (D s.Y h w) - (8 : ℂ) • D s.Y h w‖ ≤ ε
  rr : ‖M (s.T.d (s.T.d φ)) (D s.Y h w) - (2 : ℂ) • D s.Y h w‖ ≤ ε
  fs : ‖M (s.S.d φ) w - (4 : ℂ) • w‖ ≤ ε
  fr : ‖M (s.T.d φ) (D s.Y h w) - (2 : ℂ) • D s.Y h w‖ ≤ ε
  jetsG : Input g w B
  derivativeG : Regular S g
  rows : CRRows a S Z z b gaussian w ρ B d
  jetsP : Input y w BZ
  derivativeP : ∀ j, Regular (Z j) y
  zs : ∀ j, Commute (Z j).op S.op
  cr : size (fun j => a.D h A W j w) ≤ C * (h/A)
  mixed : size (fun p : ι × ι => (Z p.2).op (a.D h A W p.1 w)) +
    (Fintype.card ι : ℝ) * (h * (ρ * B)) ≤ C * (h/A)
  formBudget :
    (Cross u g w B ∧ Cross f v w B ∧ Cross f g w B ∧
      4 * ε + (mass g B * B + total u g B + total f v B + total f g B)/A ≤
        e + C * (h/A)) ∨
    (∃ r t l : ℝ, Estimate (T := s.T) w h (s.U h) (block g) r ∧
      Estimate (T := s.T) w h (block f) (s.V h A φ) t ∧ Estimate (T := s.T) w h (block f) (block g) l ∧
      4 * ε + (r+t+l)/A ≤ e + C * (h/A))
  imagBudget : 2 * ε + mass g B / A ≤ e + C * (h/A)
  rowBudget : (∑ k, rowPrice (Fintype.card ι) z ρ B (d k) ^ 2) ≤ (e + C * (h/A))^2
  zBudget : Fintype.card ι * (mass y BZ)^2 ≤ C^2

namespace OperatorData
variable {ξ : Type*} [Fintype ξ] {s : Frame ι M} {a : Coordinates ι M} {C q : ℝ}
    (p : OperatorData s a α β γ κ ν ξ C δ q)

theorem split_eq (k : ι) :
    a.D p.h p.A p.W k = crOp p.h (a.bar k) (p.b k) (p.gaussian k) := by
  unfold Coordinates.D Diff.weighted crOp
  rw [← map_smul, p.split k, map_add, add_assoc]

/-- Construct all fields of the real cell from a complex operator
decomposition. Coercivity and the transverse gain are conclusions. -/
def cell : Combined.Cell E ι C δ q where
  h := p.h
  A := p.A
  e := p.e
  w := p.w
  Y := D s.Y p.h p.w
  J := rotate E
  P := restrict (plus (s.U p.h + block p.f) (s.V p.h p.A p.φ + block p.g))
  Ps := restrict (minus (s.U p.h + block p.f) (s.V p.h p.A p.φ + block p.g))
  D := fun k => restrict (a.D p.h p.A p.W k)
  Ds := fun k => restrict (a.Ds p.h p.A p.W k)
  Z := fun j => restrict (p.Z j).op
  hh := p.hh
  ha := p.ha
  hc := p.hc
  hd := p.hd
  hdq := p.hdq
  hq := p.hq
  small := p.small
  adjP := pair_adj p.symmetricU p.symmetricV
  adjD k := real_adj (a.adjoint k p.W (p.skewU k) (p.skewV k)
    (fun x y => (p.realU k x y).symm) (fun x y => (p.realV k x y).symm) p.h p.A)
  adjZ j := real_adj (fun x y => ((p.Z j).sym x y).symm)
  curvature := by
    intro k j x
    rw [p.weight]
    exact a.real_curvature p.pluri p.hd p.ha p.h q k j x
  normalized := p.norm
  form := by
    have hn := mul_nonneg p.hd.le (size_nonneg (fun j => (p.Z j).op p.w))
    have hw : ‖p.w‖ ≤ 1 := by linarith only [p.norm, hn, norm_nonneg (D s.Y p.h p.w)]
    have hy : ‖D s.Y p.h p.w‖ ≤ 1 := by linarith only [p.norm, hn, norm_nonneg p.w]
    rcases p.formBudget with ⟨h₁,h₂,h₃,h₄⟩ | ⟨r,t,l,h₁,h₂,h₃,h₄⟩
    · apply le_trans (sub_le_sub_left h₄ _)
      exact spray_form s p.axial p.skewY p.hh p.hmax p.ha hw hy p.ss p.sr p.rr
        p.u p.v p.f p.g p.S p.modelU p.modelV p.input p.jetsG p.derivativeG h₁ h₂ h₃
    · apply le_trans (sub_le_sub_left h₄ _)
      exact cell_form s p.axial p.skewY p.hh p.ha hw hy p.ss p.sr p.rr
        (h₁.sound p.hh.le p.hmax) (h₂.sound p.hh.le p.hmax) (h₃.sound p.hh.le p.hmax)
  imaginary := by
    have hi := imaginary s p.φ (s.U p.h + block p.f) p.ha p.fs p.fr p.beta p.g p.jetsG
    simp only [← p.zMom] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add_left p.imagBudget _)
      (mul_nonneg (by norm_num) p.ha.le))
  transverse := by
    rw [p.normalPs]
    simp only [p.split_eq]
    exact p.rows.transverse p.hh p.hmax
      (add_nonneg p.he (mul_nonneg p.hc (div_pos p.hh p.ha).le)) p.rowBudget
  cr := p.cr
  matrixCR := by
    apply le_trans _ p.mixed
    apply add_le_add le_rfl
    simp only [p.split_eq]
    exact p.rows.matrix_error p.hh.le
  sprayZ := by
    rw [p.normalP]
    exact z_derivatives p.Z p.S p.y p.jetsP p.derivativeP p.zs p.hh.le p.hc p.zBudget

theorem coercive (hL : Combined.threshold (Fintype.card ι) C δ q ≤ p.A / p.h) :
    1 / 10 ≤ ‖(plus (s.U p.h + block p.f) (s.V p.h p.A p.φ + block p.g)) p.w‖ ^ 2 /
      (2 * p.h * p.A) := p.cell.coercive hL

end OperatorData

end
end OnePatch.Perturbation

#print axioms OnePatch.Perturbation.imaginary
#print axioms OnePatch.Perturbation.Estimate.sound
#print axioms OnePatch.Perturbation.OperatorData.cell
#print axioms OnePatch.Perturbation.OperatorData.coercive
