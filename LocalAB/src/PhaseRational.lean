import PhaseJets

/-! Uniform comparison between a rational phase and its axial model.
The constants are set before any choices of q or σ. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {D : Set X} {n : ℕ} {K M σ : ℝ}

def recipCost (n : ℕ) (M : ℝ) := invCap (1+M+M) n
def recipDiffCost (n : ℕ) (M : ℝ) :=
  2^n*(2^n*M*recipCost n M)*recipCost n M

theorem inv_perturbation {u : Coef X}
    (ho : IsOpen Ω) (hg : Jet Ω D n g (1+M))
    (he : Jet Ω D n (f-g) (M*σ)) (hM : 0 ≤ M) (hσ : σ ≤ 1)
    (h₁ : ∀ x ∈ Ω, 1/2 ≤ ‖f.val x‖) (h₂ : ∀ x ∈ Ω, 1/2 ≤ ‖g.val x‖)
    (hv : Reciprocal Ω f v) (hu : Reciprocal Ω g u) :
    Jet Ω D n v (recipCost n M) ∧ Jet Ω D n u (recipCost n M) ∧
    Jet Ω D n (v-u) (recipDiffCost n M * σ) := by
  have hf := hg.add (he.mono (mul_le_of_le_one_right hM hσ))
  rw [add_sub_cancel] at hf
  have hvj := hv.jets ho hf h₁
  have huj := hu.jets ho (hg.mono (le_add_of_nonneg_right hM)) h₂
  refine ⟨hvj,huj,?_⟩
  have he' := he.neg
  rw [neg_sub] at he'
  apply (((he'.mul hvj).mul huj).congr ho (hv.difference hu).symm).mono
  unfold recipDiffCost recipCost
  exact le_of_eq (by ring)

def fourthCost (n : ℕ) (M : ℝ) := sqCost n (sqCost n M)
def fourthDiffCost (n : ℕ) (M K : ℝ) :=
  sqDiffCost n (sqCost n M) (sqDiffCost n M K)

theorem Jet.fourth (hf : Jet Ω D n f M) :
    Jet Ω D n (f^4) (fourthCost n M) := by
  rw [show f^4 = (f^2)^2 by ring]
  exact hf.squareCap.squareCap

theorem Jet.fourth_diff (hf : Jet Ω D n f M) (hg : Jet Ω D n g M)
    (he : Jet Ω D n (f-g) (K*σ)) :
    Jet Ω D n (f^4-g^4) (fourthDiffCost n M K * σ) := by
  rw [show f^4 = (f^2)^2 by ring, show g^4 = (g^2)^2 by ring]
  exact hf.squareCap.sq_diff hg.squareCap (hf.sq_diff hg he)

def axialCost (n : ℕ) (M : ℝ) := 2^n*sqCost n M*fourthCost n (recipCost n M)
def diffCost (n : ℕ) (M : ℝ) :=
  2^n*sqCost n M*fourthDiffCost n (recipCost n M) (recipDiffCost n M)
def penCost (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) :=
  sqCost n (M+1) + M + Fintype.card ι * sqCost n M
def phaseCostAt (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) :=
  max 1 (max (axialCost n M) (max (diffCost n M) (penCost ι n M)))
def phaseCost (ι : Type*) [Fintype ι] (M : ℝ) := phaseCostAt ι 12 M

theorem phaseCost_one (ι : Type*) [Fintype ι] (_hM : 1 ≤ M) : 1 ≤ phaseCost ι M :=
  le_max_left _ _

theorem phaseCost_bound (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) {q σ : ℝ}
    (hq : 0 ≤ q) (hσ : 0 ≤ σ) :
    diffCost n M * σ + q * penCost ι n M ≤ phaseCostAt ι n M * (q + σ) := by
  have hp : max (diffCost n M) (penCost ι n M) ≤ phaseCostAt ι n M :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_add, add_comm, mul_comm q]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hp) hq)
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hp) hσ)

theorem one_sub_lower (hs : sizeOn Ω S (1/2)) :
    ∀ x ∈ Ω, 1/2 ≤ ‖(1-S:Coef X).val x‖ := by
  intro x hx
  apply le_trans _ (norm_sub_norm_le (1:ℂ) (S.val x))
  rw [norm_one]
  linarith only [hs x hx]

variable [MeasurableSpace X] {μ : Measure X} [DecidableEq ι] [Fintype ι]
  {a : Curvature.Coordinates ι (mult μ Ω)} {E d φ₀ φ : Coef X} {u₀ : ι → ℝ} {d₀ q : ℝ}

theorem penalty_jet (hr : Jet Ω D n r M) (he : Jet Ω D n E M)
    (hb : ∀ i, Jet Ω D n (complexSlope a i) M) :
    Jet Ω D n (penalty a r E) (penCost ι n M) :=
  (((hr.sub (Jet.one Ω D n)).squareCap).add he).add
    (Jet.sum_const (fun i => (hb i).squareCap))

theorem phase_estimate_at (D : Set X) (p : PhaseData a r E d φ₀ u₀ d₀ q)
    (hM : 1 ≤ M) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hq : 0 ≤ q)
    (hr : Jet Ω D n r M) (he : Jet Ω D n E M)
    (hb : ∀ i, Jet Ω D n (complexSlope a i) M)
    (hS : Jet Ω D n S M) (hs : sizeOn Ω S (1/2))
    (hD : Jet Ω D n (denominator a d u₀ d₀ - (1-S)) (M*σ))
    (hφ : ∀ x ∈ Ω, φ.val x = ((r.val x ^ 2 / (1-S.val x)^4).re:ℂ)) :
    Jet Ω D n φ (phaseCostAt ι n M) ∧
    Jet Ω D n (φ₀ - φ) (phaseCostAt ι n M * (q + σ)) := by
  have h₁ : ∀ x ∈ Ω, 1/2 ≤ ‖(denominator a d u₀ d₀).val x‖ :=
    fun _ hx => p.small.lower hx
  have h₂ := one_sub_lower hs
  obtain ⟨v,hv⟩ := reciprocal_exists h₁
  obtain ⟨u,hu⟩ := reciprocal_exists h₂
  obtain ⟨hvj,huj,hju⟩ := inv_perturbation p.cell ((Jet.one Ω D n).sub hS) hD
    (zero_le_one.trans hM) hσ' h₁ h₂ hv hu
  constructor
  · have h : axialCost n M ≤ phaseCostAt ι n M :=
      (le_max_left _ _).trans (le_max_right _ _)
    apply ((hr.squareCap.mul huj.fourth).mono h).realpart p.cell
    intro x hx
    change φ.val x = ((r.val x^2 * u.val x^4).re:ℂ)
    rw [hu.value hx,inv_pow,hφ x hx,div_eq_mul_inv]
    rfl
  · have hxj : Jet Ω D n (r^2*(v^4-u^4)) (diffCost n M * σ) := by
      apply (hr.squareCap.mul (hvj.fourth_diff huj hju)).mono
      unfold diffCost sqCost
      exact le_of_eq (by rw [mul_assoc (2^n * _)])
    have hj := hxj.add ((penalty_jet hr he hb).realScale q hq)
    apply (hj.mono (phaseCost_bound ι n M hq hσ)).realpart p.cell
    intro x hx
    change φ₀.val x - φ.val x =
      ((r.val x^2 * (v.val x^4 - u.val x^4) + (q:ℂ)*(penalty a r E).val x).re:ℂ)
    rw [p.identity x hx,hφ x hx,← ofReal_sub,← Complex.sub_re,hv.value hx,hu.value hx,
      inv_pow,inv_pow,div_eq_mul_inv,div_eq_mul_inv]
    congr 2
    change _ = r.val x^2 * (_ - ((1-S.val x)^4)⁻¹) + _
    ring

theorem phase_estimate (D : Set X) (p : PhaseData a r E d φ₀ u₀ d₀ q)
    (hM : 1 ≤ M) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) (hq : 0 ≤ q)
    (hr : Jet Ω D 12 r M) (he : Jet Ω D 12 E M)
    (hb : ∀ i, Jet Ω D 12 (complexSlope a i) M)
    (hS : Jet Ω D 12 S M) (hs : sizeOn Ω S (1/2))
    (hD : Jet Ω D 12 (denominator a d u₀ d₀ - (1-S)) (M*σ))
    (hφ : ∀ x ∈ Ω, φ.val x = ((r.val x ^ 2 / (1-S.val x)^4).re:ℂ)) :
    Jet Ω D 12 φ (phaseCost ι M) ∧
    Jet Ω D 12 (φ₀ - φ) (phaseCost ι M * (q + σ)) :=
  phase_estimate_at D p hM hσ hσ' hq hr he hb hS hs hD hφ

end
end OnePatch.Physical.Geometry
