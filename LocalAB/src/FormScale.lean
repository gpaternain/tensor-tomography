import BlockPrices

namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Model Perturbation
open scoped InnerProductSpace ComplexConjugate
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {Ω : Set X} {s : Form X ι} {w : Test μ Ω} {h δ B A : ℝ}

/-- Only the slope component of each perturbation needs the larger jet norm. -/
def fee (τ η t B δ : ℝ) := τ*B^2 + (η+t)*(B^2+(B/δ)^2)
def pref (K : ℝ) := (1+102*K)*K

variable {α β γ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]
  {u : α → Mon μ Ω s h} {v : β → Mon μ Ω s h} {f : γ → Mon μ Ω s h} {g : κ → Mon μ Ω s h}
  {df : γ → ℝ} {dg : κ → ℝ} {K τ η ε C e : ℝ}

structure Rates (s : Form X ι) (u : α → Mon μ Ω s h) (v : β → Mon μ Ω s h)
    (f : γ → Mon μ Ω s h) (g : κ → Mon μ Ω s h)
    (df : γ → ℝ) (dg : κ → ℝ) (A K τ η : ℝ) : Prop where
  pos : 0 ≤ K
  weight : 0 ≤ τ
  spray : 0 ≤ η
  realModel : coeffSum u ≤ K
  imagModel : coeffSum v ≤ A*K
  rough : coeffSum f ≤ K
  realPart : coeffSum f ≤ K*(τ+(η+h/A))
  imagPart : coeffSum g ≤ A*K*(τ+(η+h/A))
  realSlope : ∑ i, df i ≤ K*(η+h/A)
  imagSlope : ∑ i, dg i ≤ A*K*(η+h/A)

def formCost (s : Form X ι) (u : α → Mon μ Ω s h) (v : β → Mon μ Ω s h)
    (f : γ → Mon μ Ω s h) (g : κ → Mon μ Ω s h)
    (df : γ → ℝ) (dg : κ → ℝ) (δ B : ℝ) :=
  (bill g dg δ B + 34 * coeffSum u * bill g dg δ B) +
    34 * coeffSum v * bill f df δ B + 34 * coeffSum f * bill g dg δ B

theorem Rates.form (p : Rates s u v f g df dg A K τ η)
    (pf : Pert s f df) (pg : Pert s g dg) (ha : 0 < A) (B δ : ℝ) :
    formCost s u v f g df dg δ B / A ≤ pref K * fee τ η (h/A) B δ := by
  have hk := p.pos
  let F := fee τ η (h/A) B δ
  have h₁ : bill f df δ B ≤ K*F :=
    (add_le_add (mul_le_mul_of_nonneg_right p.realPart (sq_nonneg B))
      (mul_le_mul_of_nonneg_right p.realSlope (sq_nonneg (B/δ)))).trans_eq
      (by unfold F fee; ring)
  have h₂ : bill g dg δ B ≤ A*K*F :=
    (add_le_add (mul_le_mul_of_nonneg_right p.imagPart (sq_nonneg B))
      (mul_le_mul_of_nonneg_right p.imagSlope (sq_nonneg (B/δ)))).trans_eq
      (by unfold F fee; ring)
  apply (div_le_iff₀ ha).mpr
  have hp : 0 ≤ 34 * K := by positivity
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left p.realModel (by norm_num : (0:ℝ) ≤ 34))
    h₂ (pg.pos_bill δ B) hp
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left p.imagModel (by norm_num : (0:ℝ) ≤ 34))
    h₁ (pf.pos_bill δ B) (by positivity)
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left p.rough (by norm_num : (0:ℝ) ≤ 34))
    h₂ (pg.pos_bill δ B) hp
  exact (add_le_add (add_le_add (add_le_add h₂ h₃) h₄) h₅).trans_eq
    (by unfold pref F; ring)

structure Small (K τ η B δ ε e C : ℝ) : Prop where
  freeze : 0 ≤ ε
  form : 4*ε + pref K * (τ*B^2 + η*(B^2+(B/δ)^2)) ≤ e
  formL : pref K * (B^2+(B/δ)^2) ≤ C
  imag : 2*ε + K*(τ+η)*B ≤ e
  imagL : K*B ≤ C

theorem Rates.imag (p : Rates s u v f g df dg A K τ η) (hs : Small K τ η B δ ε e C)
    (hh : 0 ≤ h) (ha : 0 < A) (hb : 0 ≤ B) :
    2*ε + mass g B / A ≤ e + C * (h/A) := by
  rw [mass_eq]
  have hx : coeffSum g * B / A ≤ K*(τ+η)*B + K*B*(h/A) := by
    apply (div_le_iff₀ ha).mpr
    exact (mul_le_mul_of_nonneg_right p.imagPart hb).trans_eq (by ring)
  linarith only [hx,hs.imag,mul_le_mul_of_nonneg_right hs.imagL (div_nonneg hh ha.le)]

theorem Rates.scaled (p : Rates s u v f g df dg A K τ η) (hs : Small K τ η B δ ε e C)
    (pf : Pert s f df) (pg : Pert s g dg) (hh : 0 ≤ h) (ha : 0 < A) :
    4*ε + formCost s u v f g df dg δ B / A ≤ e + C*(h/A) := by
  have ht := p.form pf pg ha B δ
  unfold fee at ht
  linarith only [ht,hs.form,mul_le_mul_of_nonneg_right hs.formL (div_nonneg hh ha.le)]

end
end OnePatch.Physical
