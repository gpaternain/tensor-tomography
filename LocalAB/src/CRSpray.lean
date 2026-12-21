import Spray

/-!
# The transverse commutator for a perturbed spray

Split the conjugated Cauchy–Riemann equation as hL + M b + M g, where
L is ∂_{bar B}, b is the derivative of the small perturbation times A
and g is the Gaussian contribution. Only derivatives of b enter the
estimates below. The size of g is immaterial.
-/

namespace OnePatch.Perturbation
open Curvature Model Complex
noncomputable section
variable {E R ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Op E}
    {h B ρ : ℝ} {T L : Diff M} {w : E} {b g : R}

def crOp (h : ℝ) (L : Diff M) (b g : R) := (h : ℂ) • L.op + M b + M g

private theorem commuteM (a b : R) : Commute (M a) (M b) := by
  show M a * M b = M b * M a
  rw [← map_mul, mul_comm, map_mul]

private theorem spray_ih_norm (hh : 0 ≤ h) : ‖-I * (h : ℂ)‖ = h := by
  rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hh]

theorem cr_product (h : ℝ) (L : Diff M) (b g a : R) (F : Op E) :
    Curvature.comm (crOp h L b g) (M a * F) =
      (h : ℂ) • (M (L.d a) * F) + M a * Curvature.comm (crOp h L b g) F := by
  have hd : Curvature.comm (crOp h L b g) (M a) = (h : ℂ) • M (L.d a) := by
    ext x
    have he (f : R) : M f (M a x) = M a (M f x) :=
      LinearMap.congr_fun (commuteM (M := M) f a).eq x
    simp only [Curvature.comm, crOp, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.mul_apply, map_add, map_smul, L.leibniz, smul_add,
      he b, he g]
    abel
  rw [← smul_mul_assoc, ← hd]
  simp only [Curvature.comm, sub_mul, mul_sub, mul_assoc]
  abel

theorem cr_bare {F : Op E} (hf : Commute L.op F) (hg : Commute (M g) F) :
    Curvature.comm (crOp h L b g) F = -Curvature.comm F (M b) := by
  simp only [Curvature.comm, crOp, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, hf.eq, hg.eq]
  abel

theorem cr_direction (X : Direction M h) (hh : 0 ≤ h) (hp : 0 ≤ ρ)
    (hf : Commute L.op X.op) (hg : Commute (M g) X.op)
    (hx : Bound M (X.d b) ρ) (hw : ‖w‖ ≤ B) :
    ‖Curvature.comm (crOp h L b g) X.op w‖ ≤ h * (ρ * B) := by
  rw [cr_bare hf hg, X.rule, LinearMap.neg_apply, norm_neg, LinearMap.smul_apply,
    norm_smul, spray_ih_norm hh]
  exact mul_le_mul_of_nonneg_left ((hx w).trans (mul_le_mul_of_nonneg_left hw hp)) hh

namespace Term
variable (p : Term T h)

/-- Ordinary coefficient requirements, including a bound d on ∂_{bar B}a.
There are no derivatives of the large Gaussian in the jet estimates. -/
structure CRData (L : Diff M) (b g : R) (w : E) (ρ d B : ℝ) : Prop where
  commuteL : Commute L.op p.bare
  commuteG : Commute (M g) p.bare
  jets : Jets T b p.n ρ
  mixed : Jets T (p.X.d b) p.n ρ
  coeff : Bound M p.a p.c
  pos : 0 ≤ d
  bar : Bound M (L.d p.a) d
  input : Samples (D T h) w p.n B
  differentiated : Samples (D T h) (p.X.op w) p.n B

def crPrice (ρ d B : ℝ) := d * B + p.c * (2 * 2 ^ p.n * ρ * B)

theorem cr_bound {d : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1) (hp : 0 ≤ ρ)
    (hd : p.CRData L b g w ρ d B) :
    ‖Curvature.comm (crOp h L b g) p.op w‖ ≤ h * p.crPrice ρ d B := by
  have hbare : ‖p.bare w‖ ≤ B := by
    rw [bare, (p.radial.pow_right p.n).eq, Module.End.mul_apply]
    exact hd.differentiated _ le_rfl
  have he : Curvature.comm p.bare (M b) w =
      Curvature.comm (D T h ^ p.n) (M b) (p.X.op w) +
      (-I * (h : ℂ)) • (D T h ^ p.n) (M (p.X.d b) w) := by
    have ht := LinearMap.congr_fun (p.X.rule b) w
    simp only [Curvature.comm, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply] at ht
    rw [bare, (p.radial.pow_right p.n).eq]
    simp only [Curvature.comm, LinearMap.sub_apply, Module.End.mul_apply,
      sub_eq_iff_eq_add.mp ht, map_add, map_smul]
    abel
  have hb : ‖Curvature.comm p.bare (M b) w‖ ≤ h * (2 * 2 ^ p.n * ρ * B) := by
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_smul, spray_ih_norm hh]
    exact (add_le_add (radial_comm hh hh' hp hd.jets hd.differentiated)
      (mul_le_mul_of_nonneg_left (radial_product hh hh' hp hd.mixed hd.input) hh)).trans_eq
        (by ring)
  rw [op, cr_product, cr_bare hd.commuteL hd.commuteG, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    LinearMap.neg_apply, map_neg]
  apply (norm_add_le _ _).trans
  rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hh]
  have h₁ := mul_le_mul_of_nonneg_left
    ((hd.bar _).trans (mul_le_mul_of_nonneg_left hbare hd.pos)) hh
  have h₂ := (hd.coeff _).trans (mul_le_mul_of_nonneg_left hb p.pos)
  exact (add_le_add h₁ h₂).trans_eq (by unfold crPrice; ring)

end Term

theorem cr_block [Fintype κ] (z : κ → Term T h) {d : κ → ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hp : 0 ≤ ρ)
    (hd : ∀ i, (z i).CRData L b g w ρ (d i) B) :
    ‖Curvature.comm (crOp h L b g) (block z) w‖ ≤ h * ∑ i, (z i).crPrice ρ (d i) B := by
  simp only [Curvature.comm, block, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (z i).cr_bound hh hh' hp (hd i))

variable [Fintype ι] [DecidableEq ι]
def zPart (s : Coordinates ι M) (Z : ι → Direction M h) :=
  ∑ j, M (s.Bstar j) * (Z j).op

theorem zPart_comm (s : Coordinates ι M) (Z : ι → Direction M h) (k : ι) (b g : R) :
    Curvature.comm (crOp h (s.bar k) b g) (zPart s Z) =
      (h : ℂ) • (Z k).op +
        ∑ j, M (s.Bstar j) * Curvature.comm (crOp h (s.bar k) b g) (Z j).op := by
  have he (U : Op E) (F : ι → Op E) :
      Curvature.comm U (∑ j, F j) = ∑ j, Curvature.comm U (F j) := by
    simp only [Curvature.comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [zPart, he]
  simp only [cr_product, s.bar_Bstar, Finset.sum_add_distrib]
  simp [apply_ite M, ite_mul]

variable [Fintype κ]

/-- The only bare Z derivative in the adjoint is multiplied by the
conjugate coordinate. All other terms are in the normal ordered block z. -/
structure CRRows (s : Coordinates ι M) (S : Direction M h) (Z : ι → Direction M h)
    (z : κ → Term T h) (b g : ι → R) (w : E) (ρ B : ℝ) (d : ι → κ → ℝ) : Prop where
  pos : 0 ≤ ρ
  hw : ‖w‖ ≤ B
  bs : ∀ k, Bound M (S.d (b k)) ρ
  bz : ∀ k j, Bound M ((Z j).d (b k)) ρ
  coord : ∀ j, Bound M (s.Bstar j) 1
  ls : ∀ k, Commute (s.bar k).op S.op
  lz : ∀ k j, Commute (s.bar k).op (Z j).op
  gs : ∀ k, Commute (M (g k)) S.op
  gz : ∀ k j, Commute (M (g k)) (Z j).op
  terms : ∀ k i, (z i).CRData (s.bar k) (b k) (g k) w ρ (d k i) B

def rowPrice (n : ℕ) (z : κ → Term T h) (ρ B : ℝ) (d : κ → ℝ) :=
  ρ * B + (∑ i, (z i).crPrice ρ (d i) B) + n * (ρ * B)

private theorem commAdd (U V W : Op E) :
    Curvature.comm U (V + W) = Curvature.comm U V + Curvature.comm U W := by
  simp only [Curvature.comm, mul_add, add_mul]
  abel

theorem CRRows.row {s : Coordinates ι M} {S : Direction M h} {Z : ι → Direction M h}
    {z : κ → Term T h} {b g : ι → R} {d : ι → κ → ℝ}
    (p : CRRows s S Z z b g w ρ B d) (hh : 0 ≤ h) (hh' : h ≤ 1) (k : ι) :
    ‖Curvature.comm (crOp h (s.bar k) (b k) (g k))
      (S.op + block z + zPart s Z) w - (h : ℂ) • (Z k).op w‖ ≤
      h * rowPrice (Fintype.card ι) z ρ B (d k) := by
  let X := crOp h (s.bar k) (b k) (g k)
  have hS := cr_direction S hh p.pos (p.ls k) (p.gs k) (p.bs k) p.hw
  have hz := cr_block z hh hh' p.pos (p.terms k)
  have hZ : ‖∑ j, M (s.Bstar j) (Curvature.comm X (Z j).op w)‖ ≤
      Fintype.card ι * (h * (ρ * B)) := by
    apply (norm_sum_le _ _).trans
    have he (j : ι) : ‖M (s.Bstar j) (Curvature.comm X (Z j).op w)‖ ≤ h * (ρ * B) := by
      apply (p.coord j _).trans
      rw [one_mul]
      exact cr_direction (Z j) hh p.pos (p.lz k j) (p.gz k j) (p.bz k j) p.hw
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => he j)
  rw [commAdd, commAdd, zPart_comm]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply]
  generalize (h : ℂ) • (Z k).op w = u
  rw [show ∀ x y : E, x + (u + y) - u = x + y by intros; abel]
  have h₁ := (norm_add_le _ _).trans (add_le_add hS hz)
  exact (norm_add_le _ _).trans ((add_le_add h₁ hZ).trans_eq (by unfold rowPrice; ring))

attribute [local instance] realSpace
open Transverse

omit [InnerProductSpace ℂ E] [DecidableEq ι] in
theorem size_budget {v : ι → E} {p : ι → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ j, ‖v j‖ ≤ p j) (hp : (∑ j, (p j)^2) ≤ r^2) : size v ≤ r := by
  apply (sq_le_sq₀ (size_nonneg _) hr).mp
  rw [size_sq]
  exact (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hv j) 2).trans hp

theorem CRRows.transverse {s : Coordinates ι M} {S : Direction M h} {Z : ι → Direction M h}
    {z : κ → Term T h} {b g : ι → R} {d : ι → κ → ℝ}
    (p : CRRows s S Z z b g w ρ B d) (hh : 0 < h) (hh' : h ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (budget : (∑ k, rowPrice (Fintype.card ι) z ρ B (d k) ^ 2) ≤ r^2) :
    size (error (fun k => restrict (crOp h (s.bar k) (b k) (g k)))
      (restrict (S.op + block z + zPart s Z)) (fun j => restrict (Z j).op) w h) ≤ r := by
  refine size_budget hr (fun k => ?_) budget
  have he := p.row hh.le hh' k
  let v := Curvature.comm (crOp h (s.bar k) (b k) (g k)) (S.op + block z + zPart s Z) w
  let y := (Z k).op w
  change ‖h⁻¹ • v - y‖ ≤ _
  change ‖v - (h : ℂ) • y‖ ≤ _ at he
  rw [show (h : ℂ) • y = h • y from algebraMap_smul ℂ h y] at he
  rw [show h⁻¹ • v - y = h⁻¹ • (v - h • y) by rw [smul_sub, inv_smul_smul₀ hh.ne'],
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), inv_mul_le_iff₀ hh]
  exact he

omit [Fintype κ] in
theorem CRRows.matrix_error {s : Coordinates ι M} {S : Direction M h} {Z : ι → Direction M h}
    {z : κ → Term T h} {b g : ι → R} {d : ι → κ → ℝ}
    (p : CRRows s S Z z b g w ρ B d) (hh : 0 ≤ h) :
    size (fun r : ι × ι => bracket (restrict (crOp h (s.bar r.2) (b r.2) (g r.2)))
      (restrict (Z r.1).op) w) ≤ (Fintype.card ι : ℝ) * (h * (ρ * B)) := by
  have hp := p.pos
  have hb := (norm_nonneg _).trans p.hw
  refine size_budget (p := fun _ => h * (ρ * B)) (by positivity) (fun r => ?_) ?_
  · exact cr_direction (Z r.1) hh hp (p.lz r.2 r.1) (p.gz r.2 r.1) (p.bz r.2 r.1) p.hw
  · apply le_of_eq
    simp [Fintype.card_prod, sq]
    ring

omit [DecidableEq ι] in
theorem z_derivatives (Z : ι → Direction M h) (S : Direction M h) (u : κ → Term T h)
    (hu : Input u w B) (hz : ∀ j, Regular (Z j) u)
    (hs : ∀ j, Commute (Z j).op S.op) (hh : 0 ≤ h) {C : ℝ} (hc : 0 ≤ C)
    (budget : Fintype.card ι * (mass u B)^2 ≤ C^2) :
    size (fun j => bracket (restrict (S.op + block u)) (restrict (Z j).op) w) ≤ C * h := by
  refine size_budget (p := fun _ => h * mass u B) (mul_nonneg hc hh) (fun j => ?_) ?_
  · change ‖Curvature.comm (S.op + block u) (Z j).op w‖ ≤ _
    rw [show Curvature.comm (S.op + block u) (Z j).op =
        -Curvature.comm (Z j).op (S.op + block u) by simp [Curvature.comm],
      commAdd, show Curvature.comm (Z j).op S.op = 0 from sub_eq_zero.mpr (hs j).eq,
      zero_add, LinearMap.neg_apply, norm_neg]
    exact hu.derivative (hz j) hh
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
    rw [mul_comm (h^2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right budget (sq_nonneg _)

end
end OnePatch.Perturbation
#print axioms OnePatch.Perturbation.Term.cr_bound
#print axioms OnePatch.Perturbation.zPart_comm
#print axioms OnePatch.Perturbation.CRRows.transverse
#print axioms OnePatch.Perturbation.CRRows.matrix_error
#print axioms OnePatch.Perturbation.z_derivatives
