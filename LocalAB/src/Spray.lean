import PerturbedForm

/-!
# Assembly of finite spray perturbations
The two unperturbed operators are supplied in normal order, with D_S
separated from the finite sum. Only coefficients, their derivatives and
input jets enter the bounds on the commutator increment.
-/
namespace OnePatch.Perturbation
open Curvature Model
open scoped InnerProductSpace
noncomputable section

variable {E R ι κ α β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
    {h B : ℝ} {T : Diff M} {w : E}

def block [Fintype ι] (u : ι → Term T h) := ∑ i, (u i).op

structure Cross (u : ι → Term T h) (v : κ → Term T h) (w : E) (B : ℝ) : Prop where
  left : ∀ i j, (u i).Data (v j) w B
  right : ∀ j i, (v j).Data (u i) w B

structure Input (u : ι → Term T h) (w : E) (B : ℝ) : Prop where
  coeff : ∀ i, Bound M (u i).a (u i).c
  samples : ∀ i, Samples (D T h) ((u i).X.op w) (u i).n B

structure Regular (X : Direction M h) (u : ι → Term T h) : Prop where
  radial : Commute X.op (D T h)
  other : ∀ i, Commute X.op (u i).X.op
  deriv : ∀ i, Bound M (X.d (u i).a) (u i).c

variable [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

def mass (u : ι → Term T h) (B : ℝ) := ∑ i, (u i).c * B
def total (u : ι → Term T h) (v : κ → Term T h) (B : ℝ) :=
  ∑ i, ∑ j, (u i).price (v j) B

theorem Input.action {u : ι → Term T h} (hu : Input u w B) :
    ‖block u w‖ ≤ mass u B := by
  rw [block, LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (u i).action (hu.coeff i) (hu.samples i))

theorem Input.derivative {u : ι → Term T h} (hu : Input u w B)
    {X : Direction M h} (hx : Regular X u) (hh : 0 ≤ h) :
    ‖Curvature.comm X.op (block u) w‖ ≤ h * mass u B := by
  simp only [Curvature.comm, block, mass, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, LinearMap.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (u i).derivative X hh (hx.deriv i) (hx.other i) hx.radial (hu.samples i))

theorem Cross.cost {u : ι → Term T h} {v : κ → Term T h} (p : Cross u v w B)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hw : ‖w‖ ≤ B) :
    Cost w h (block u) (block v) (total u v B) :=
  Term.estimate_sum u v hh hh' hw p.left p.right

/-- The three independent commutators required by cell_form. In
particular their estimates involve no D_S jet of w. -/
theorem spray_costs (u : ι → Term T h) (v : κ → Term T h)
    (f : α → Term T h) (g : β → Term T h) (S : Direction M h)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hw : ‖w‖ ≤ B)
    (hg : Input g w B) (hsg : Regular S g)
    (hug : Cross u g w B) (hfv : Cross f v w B) (hfg : Cross f g w B) :
    Cost w h (S.op + block u) (block g) (mass g B * B + total u g B) ∧
    Cost w h (block f) (block v) (total f v B) ∧
    Cost w h (block f) (block g) (total f g B) := by
  have hs : Cost w h S.op (block g) (mass g B * B) := by
    unfold Cost
    apply (norm_inner_le_norm _ _).trans
    have hc := hg.derivative hsg hh
    exact (mul_le_mul hc hw (norm_nonneg _) ((norm_nonneg _).trans hc)).trans_eq (by ring)
  exact ⟨hs.add (hug.cost hh hh' hw), hfv.cost hh hh' hw, hfg.cost hh hh' hw⟩

/-- The perturbative contribution to (6.2) for a finite sum of arbitrary
radial order, with one optional angular derivative per summand. -/
theorem spray_increment (u : ι → Term T h) (v : κ → Term T h)
    (f : α → Term T h) (g : β → Term T h) (S : Direction M h)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hw : ‖w‖ ≤ B)
    (hg : Input g w B) (hsg : Regular S g)
    (hug : Cross u g w B) (hfv : Cross f v w B) (hfg : Cross f g w B) :
    let U := S.op + block u
    let V := block v
    let U' := U + block f
    let V' := V + block g
    ‖⟪Curvature.comm (minus U' V') (plus U' V') w,w⟫_ℂ -
      ⟪Curvature.comm (minus U V) (plus U V) w,w⟫_ℂ‖ ≤
      2 * h * (mass g B * B + total u g B + total f v B + total f g B) := by
  obtain ⟨ha,hb,hc⟩ := spray_costs u v f g S hh hh' hw hg hsg hug hfv hfg
  exact difference _ _ _ _ ha hb hc

attribute [local instance] realSpace

/-- Apply the coefficient and jet bounds directly to the frozen model.
The two normal-order identities specify the input operators. -/
theorem spray_form {σ : Type*} [Fintype σ] (s : Frame σ M) {φ : R}
    (hφ : Axial s.Y s.Z φ)
    (hy : ∀ x y, ⟪s.Y.op x, y⟫_ℂ = -⟪x, s.Y.op y⟫_ℂ)
    {ε A : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (ha : 0 < A)
    (hw : ‖w‖ ≤ 1) (hd : ‖D s.Y h w‖ ≤ 1)
    (hss : ‖M (s.S.d (s.S.d φ)) w - (20 : ℂ) • w‖ ≤ ε)
    (hsr : ‖M (s.S.d (s.T.d φ)) (D s.Y h w) - (8 : ℂ) • D s.Y h w‖ ≤ ε)
    (hrr : ‖M (s.T.d (s.T.d φ)) (D s.Y h w) - (2 : ℂ) • D s.Y h w‖ ≤ ε)
    (u : ι → Term s.T h) (v : κ → Term s.T h)
    (f : α → Term s.T h) (g : β → Term s.T h) (S : Direction M h)
    (hu : s.U h = S.op + block u) (hv : s.V h A φ = block v)
    (hB : ‖w‖ ≤ B) (hg : Input g w B) (hsg : Regular S g)
    (hug : Cross u g w B) (hfv : Cross f v w B) (hfg : Cross f g w B) :
    let P := plus (s.U h + block f) (s.V h A φ + block g)
    let Ps := minus (s.U h + block f) (s.V h A φ + block g)
    Closure.Q w (D s.Y h w) -
      (4*ε + (mass g B * B + total u g B + total f v B + total f g B)/A) ≤
      ⟪Transverse.bracket (restrict Ps) (restrict P) w, w⟫_ℝ / (2 * h * A) := by
  obtain ⟨h₁,h₂,h₃⟩ := spray_costs u v f g S hh.le hh' hB hg hsg hug hfv hfg
  rw [← hu] at h₁
  rw [← hv] at h₂
  exact cell_form s hφ hy hh ha hw hd hss hsr hrr h₁ h₂ h₃

end
end OnePatch.Perturbation

#print axioms OnePatch.Perturbation.Input.action
#print axioms OnePatch.Perturbation.Input.derivative
#print axioms OnePatch.Perturbation.spray_costs
#print axioms OnePatch.Perturbation.spray_increment
#print axioms OnePatch.Perturbation.spray_form
