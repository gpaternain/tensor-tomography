import CellRates

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι]
  {h A M H ρ τ σ η δ q ε : ℝ}
  {φ W φ₀ : Coef X} {a : Chart μ Ω s β}

variable (a : Chart μ Ω s β) (φ W : Coef X) (hr : Normal.Reality a.frame W)
    (p : Margin H ρ σ τ η h A)
local notation "P" => (costTable μ Ω s W H ρ σ h A)
local notation "E" => (Normal.expansion a φ W hr (Margin.cap0 p) (Margin.capA p) P)


theorem cost_le (ι : Type*) [Fintype ι] (hp : 0 ≤ H) :
    (Fintype.card (Unit ⊕ ι) : ℝ) * H ≤ cellCost ι H ∧
    (Fintype.card (Bool ⊕ ι) : ℝ) * H ≤ cellCost ι H ∧
    (Fintype.card (Unit ⊕ SprayIndex ι) : ℝ) * H ≤ cellCost ι H ∧
    (Fintype.card ((Unit ⊕ Bool) ⊕ SprayIndex ι) : ℝ) * H ≤ cellCost ι H := by
  unfold cellCost
  have a := Nat.cast_nonneg (α := ℝ) (Fintype.card (Unit ⊕ ι))
  have b := Nat.cast_nonneg (α := ℝ) (Fintype.card (Bool ⊕ ι))
  have c := Nat.cast_nonneg (α := ℝ) (Fintype.card (Unit ⊕ SprayIndex ι))
  have d := Nat.cast_nonneg (α := ℝ) (Fintype.card ((Unit ⊕ Bool) ⊕ SprayIndex ι))
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_le_mul_of_nonneg_right _ hp <;> linarith only [a,b,c,d]

theorem Margin.scales (r : Margin H ρ σ τ η h A) :
    |H*ρ| ≤ H*(τ+(η+h/A)) ∧ |H*σ| ≤ H*(η+h/A) ∧
    |A*(H*ρ)| ≤ H*(A*(τ+(η+h/A))) ∧ |H*σ*(A+h)| ≤ H*(A*(η+h/A)) := by
  obtain ⟨hH,ht,he,hτ,hη⟩ := r.basic
  have hu := r.ha
  have hv := r.hh
  have hw := r.rho
  have hx := r.sig
  rw [abs_of_nonneg (by positivity : 0 ≤ H*ρ),abs_of_nonneg (by positivity : 0 ≤ H*σ),
    abs_of_nonneg (by positivity : 0 ≤ A*(H*ρ)),abs_of_nonneg (by positivity : 0 ≤ H*σ*(A+h))]
  have hp := ht.trans (le_add_of_nonneg_right (by positivity : 0 ≤ η+h/A))
  refine ⟨mul_le_mul_of_nonneg_left hp hH,mul_le_mul_of_nonneg_left
    (he.trans (le_add_of_nonneg_right (by positivity))) hH,?_,?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hu.le) hH
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hH
    rw [mul_add,mul_add,mul_div_cancel₀ _ hu.ne',mul_comm σ A]
    exact add_le_add (mul_le_mul_of_nonneg_left he hu.le) (mul_le_of_le_one_left hv r.sig')

theorem total_rates :
    Rates s (E).u (E).v (E).f (E).g (Normal.df P) (Normal.dg P) A (cellCost ι H) τ η := by
  obtain ⟨hp,_,_,ht,he⟩ := p.basic
  obtain ⟨hu,hv,hf,hg⟩ := cost_le ι hp
  obtain ⟨hu',hv'⟩ := model_costs a φ W hr p
  have hf' := real_costs a φ W hr p
  have hg' := imag_costs a φ W hr p
  have ha := p.ha
  have hh := p.hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := p.scales
  have h₅ : H*(η+h/A) ≤ H*(τ+(η+h/A)) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) hp
  have h₆ : H*(A*(η+h/A)) ≤ H*(A*(τ+(η+h/A))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) ha.le) hp
  refine ⟨hp.trans (cellCost_ge ι hp),ht,he,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold coeffSum
    simp_rw [hu']
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hu
  · unfold coeffSum
    simp_rw [hv']
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hv ha.le
  · unfold coeffSum
    apply le_trans _ hf
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    rw [hf']
    cases i with
    | inl _ => exact (abs_of_nonneg (mul_nonneg hp p.rho)).trans_le (mul_le_of_le_one_right hp p.rho')
    | inr _ => exact (abs_of_nonneg (mul_nonneg hp p.sig)).trans_le (mul_le_of_le_one_right hp p.sig')
  · apply cap_sum hf (by positivity)
    intro i
    rw [hf']
    cases i
    · exact h₁
    · exact h₂.trans h₅
  · rw [mul_comm A (cellCost ι H), mul_assoc (cellCost ι H)]
    apply cap_sum hg (by positivity)
    intro i
    rw [hg']
    cases i
    · exact h₃
    · exact h₄.trans h₆
  · apply cap_sum hf (by positivity)
    rintro (_|_)
    · exact (show 0 ≤ H*(η+h/A) by positivity)
    · exact h₂
  · rw [mul_comm A (cellCost ι H), mul_assoc (cellCost ι H)]
    apply cap_sum hg (by positivity)
    rintro (_|_)
    · exact (show 0 ≤ H*(A*(η+h/A)) by positivity)
    · exact h₄

end
end OnePatch.Physical.Geometry

