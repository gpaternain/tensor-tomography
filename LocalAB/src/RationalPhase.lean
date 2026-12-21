import LocalPhase

/-! The explicit rational phase on the cell. All equalities for the
nonpolynomial part are required only on the open region Ω. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Complex
noncomputable section
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X}
  [DecidableEq ι] {a : Coordinates ι (mult μ Ω)} {f g : Coef X}

theorem HolSlope.add (hf : HolSlope a f) (hg : HolSlope a g) : HolSlope a (f+g) := by
  intro i x hx
  rw [map_add]
  change ((a.bar i).d f).val x + ((a.bar i).d g).val x = 0
  rw [hf i x hx,hg i x hx,add_zero]

theorem HolSlope.sub (hf : HolSlope a f) (hg : HolSlope a g) : HolSlope a (f-g) := by
  intro i x hx
  rw [map_sub]
  change ((a.bar i).d f).val x - ((a.bar i).d g).val x = 0
  rw [hf i x hx,hg i x hx,sub_zero]

theorem HolSlope.scale (hf : HolSlope a f) (z : ℂ) : HolSlope a (z • f) := by
  intro i x hx
  rw [map_smul]
  change z * ((a.bar i).d f).val x = 0
  rw [hf i x hx,mul_zero]

theorem HolSlope.mul (hf : HolSlope a f) (hg : HolSlope a g) : HolSlope a (f*g) := by
  intro i x hx
  rw [(a.bar i).product]
  change ((a.bar i).d f).val x * g.val x + f.val x * ((a.bar i).d g).val x = 0
  rw [hf i x hx,hg i x hx,mul_zero,zero_mul,add_zero]

theorem HolSlope.one (a : Coordinates ι (mult μ Ω)) : HolSlope a 1 := by
  intro i x _
  have he := (a.bar i).product 1 1
  rw [one_mul, mul_one, one_mul] at he
  have h0 := (add_left_cancel ((add_zero _).trans he) : (0:Coef X) = (a.bar i).d 1)
  rw [← h0]
  rfl

theorem HolSlope.pow (hf : HolSlope a f) (n : ℕ) : HolSlope a (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact HolSlope.one a
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem HolSlope.sum [Fintype ι] {p : ι → Coef X} (hp : ∀ i, HolSlope a (p i)) :
    HolSlope a (∑ i, p i) := by
  classical
  have he (t : Finset ι) : HolSlope a (∑ i ∈ t, p i) := by
    induction t using Finset.induction_on with
    | empty =>
      intro k x _
      rw [Finset.sum_empty, map_zero]
      rfl
    | insert b t h ih => rw [Finset.sum_insert h]; exact (hp b).add ih
  exact he Finset.univ

def complexSlope (a : Coordinates ι (mult μ Ω)) (i : ι) : Coef X :=
  a.u i + I • a.β i

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem slope_holomorphic (a : Coordinates ι (mult μ Ω)) (i : ι) :
    HolSlope a (complexSlope a i) := by
  intro k
  have h : (a.bar k).d (complexSlope a i) = 0 := by
    simp only [complexSlope, Coordinates.bar, Diff.mix, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, a.du, a.db, a.vu, a.ub, smul_zero, add_zero, zero_add, smul_smul]
    rw [← add_smul,← mul_div_assoc,I_mul_I,neg_div,add_neg_cancel,zero_smul]
  rw [h]
  exact fun _ _ => rfl

variable [Fintype ι]

def denominator (a : Coordinates ι (mult μ Ω)) (d : Coef X) (u₀ : ι → ℝ) (d₀ : ℝ) :=
  d - ∑ i, ((2 * (u₀ i : ℂ)) • complexSlope a i + (d₀:ℂ) • (complexSlope a i)^2)

def penalty (a : Coordinates ι (mult μ Ω)) (r E : Coef X) :=
  (r - 1)^2 + E + ∑ i, (complexSlope a i)^2

theorem denominator_holomorphic (hd : HolSlope a f) (u₀ : ι → ℝ) (d₀ : ℝ) :
    HolSlope a (denominator a f u₀ d₀) :=
  hd.sub (HolSlope.sum fun i => ((slope_holomorphic a i).scale _).add
    (((slope_holomorphic a i).pow _).scale _))

theorem penalty_holomorphic (hr : HolSlope a f) (hE : HolSlope a g) :
    HolSlope a (penalty a f g) :=
  (((hr.sub (HolSlope.one a)).pow _).add hE).add
    (HolSlope.sum fun i => (slope_holomorphic a i).pow _)

omit [Fintype ι] in
theorem hol_quotient {F : Coef X} (ha : Straight a) (ho : IsOpen Ω)
    (hf : HolSlope a f) (hg : HolSlope a g) (hne : ∀ x ∈ Ω, g.val x ≠ 0)
    (hF : ∀ x ∈ Ω, F.val x = f.val x / g.val x) : HolSlope a F := by
  have h : vanishesOn Ω (F*g-f : Coef X) := by
    intro x hx
    change F.val x * g.val x - f.val x = 0
    rw [hF x hx,div_mul_cancel₀ _ (hne x hx),sub_self]
  intro i x hx
  have hz := bar_zero_on ha ho h i x hx
  rw [map_sub, (a.bar i).product] at hz
  change ((a.bar i).d F).val x * g.val x + F.val x * ((a.bar i).d g).val x -
    ((a.bar i).d f).val x = 0 at hz
  rw [hg i x hx, hf i x hx, mul_zero,add_zero,sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_right (hne x hx)

theorem rational_pluri {r E d φ : Coef X} (a : Coordinates ι (mult μ Ω))
    (u₀ : ι → ℝ) (d₀ q : ℝ) (ha : Straight a) (ho : IsOpen Ω)
    (hr : HolSlope a r) (hE : HolSlope a E) (hd : HolSlope a d)
    (hne : ∀ x ∈ Ω, (denominator a d u₀ d₀).val x ≠ 0)
    (F : Coef X)
    (hF : ∀ x ∈ Ω, F.val x = (r.val x)^2 / ((denominator a d u₀ d₀).val x)^4)
    (hφ : ∀ x ∈ Ω, φ.val x =
      (F.val x + (q:ℂ)*(penalty a r E).val x).re) :
    PluriOn a φ := by
  have hol : HolSlope a F := hol_quotient ha ho (hr.pow 2)
    ((denominator_holomorphic hd u₀ d₀).pow 4) (fun x hx => pow_ne_zero 4 (hne x hx)) hF
  exact pluri_real ha ho (hol.add ((penalty_holomorphic hr hE).scale q)) hφ

end
end OnePatch.Physical
