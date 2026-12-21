import OperatorCell

/-! Factor out the single global pluriharmonicity field of OperatorData.
When it holds globally we construct the original record. For local phases
the curvature relation on test functions suffices in the same proof. -/
namespace OnePatch.Physical
open Perturbation Curvature Model Complex Transverse
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] realSpace

variable {E R ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Op E}
    {h B A ε δ : ℝ} {T : Diff M} {w : E}

variable {α β γ ν : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype β] [Fintype γ] [Fintype κ] [Fintype ν]

/-- Data remaining at the interface with coefficient estimates and
localization. The index types correspond to the two unperturbed blocks,
the two perturbation blocks, and the normal-order remainder of the adjoint.
The nonadjoint is written as a single block after removing D_S. -/
structure Prepared (s : Frame ι M) (a : Coordinates ι M)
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

namespace Prepared
variable {ξ : Type*} [Fintype ξ] {s : Frame ι M} {a : Coordinates ι M} {C q : ℝ}
    (p : Prepared s a α β γ κ ν ξ C δ q)

theorem split_eq (k : ι) :
    a.D p.h p.A p.W k = crOp p.h (a.bar k) (p.b k) (p.gaussian k) := by
  unfold Coordinates.D Diff.weighted crOp
  rw [← map_smul, p.split k, map_add, add_assoc]

/-- Construct all fields of the real cell from a complex operator
decomposition. Coercivity and the transverse gain are conclusions. -/
def cell (curvature : ∀ k j (x : E),
    restrict (a.D p.h p.A p.W k) (restrict (a.Ds p.h p.A p.W j) x) -
      restrict (a.Ds p.h p.A p.W j) (restrict (a.D p.h p.A p.W k) x) =
      if k = j then (p.h*q/(δ^2*p.A)) • x else 0) : Combined.Cell E ι C δ q where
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
  curvature := curvature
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

def globalData (hφ : a.Pluriharmonic p.φ₀) : OperatorData s a α β γ κ ν ξ C δ q where
  h := p.h
  A := p.A
  w := p.w
  e := p.e
  ε := p.ε
  B := p.B
  BZ := p.BZ
  ρ := p.ρ
  φ := p.φ
  φ₀ := p.φ₀
  W := p.W
  S := p.S
  Z := p.Z
  u := p.u
  v := p.v
  f := p.f
  g := p.g
  z := p.z
  y := p.y
  b := p.b
  gaussian := p.gaussian
  d := p.d
  hh := p.hh
  hmax := p.hmax
  ha := p.ha
  he := p.he
  small := p.small
  hc := p.hc
  hd := p.hd
  hdq := p.hdq
  hq := p.hq
  axial := p.axial
  pluri := hφ
  weight := p.weight
  split := p.split
  zMom := p.zMom
  sMom := p.sMom
  modelU := p.modelU
  modelV := p.modelV
  normalP := p.normalP
  normalPs := p.normalPs
  symmetricU := p.symmetricU
  symmetricV := p.symmetricV
  skewY := p.skewY
  skewU := p.skewU
  skewV := p.skewV
  realU := p.realU
  realV := p.realV
  norm := p.norm
  input := p.input
  beta := p.beta
  ss := p.ss
  sr := p.sr
  rr := p.rr
  fs := p.fs
  fr := p.fr
  jetsG := p.jetsG
  derivativeG := p.derivativeG
  rows := p.rows
  jetsP := p.jetsP
  derivativeP := p.derivativeP
  zs := p.zs
  cr := p.cr
  mixed := p.mixed
  formBudget := p.formBudget
  imagBudget := p.imagBudget
  rowBudget := p.rowBudget
  zBudget := p.zBudget

end Prepared
end
end OnePatch.Physical
