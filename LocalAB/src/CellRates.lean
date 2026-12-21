import JetBounds

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}


abbrev SprayIndex (ι : Type*) := (i : Normal.TailIdx ι) × Bool × Normal.Path (Normal.degree i.2)

def cellCost (ι : Type*) [Fintype ι] (H : ℝ) :=
  (1 + (Fintype.card (Unit ⊕ ι) : ℝ) + Fintype.card (Bool ⊕ ι) +
      Fintype.card (Unit ⊕ SprayIndex ι) + Fintype.card ((Unit ⊕ Bool) ⊕ SprayIndex ι)) * H

variable [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [μ.IsAddHaarMeasure] [Fintype ι] [DecidableEq ι]
  {h A M H ρ τ σ η δ q ε : ℝ}
  {φ W φ₀ : Coef X} {a : Chart μ Ω s β}


structure Margin (H ρ σ τ η h A : ℝ) : Prop where
  cap : 1 ≤ H
  rho : 0 ≤ ρ
  rho' : ρ ≤ 1
  sig : 0 ≤ σ
  sig' : σ ≤ 1
  weight : H * ρ ≤ τ
  spray : H * σ ≤ η
  hh : 0 ≤ h
  ha : 0 < A

theorem Margin.basic (p : Margin H ρ σ τ η h A) :
    0 ≤ H ∧ ρ ≤ τ ∧ σ ≤ η ∧ 0 ≤ τ ∧ 0 ≤ η := by
  have ht := (le_mul_of_one_le_left p.rho p.cap).trans p.weight
  have he := (le_mul_of_one_le_left p.sig p.cap).trans p.spray
  exact ⟨zero_le_one.trans p.cap,ht,he,p.rho.trans ht,p.sig.trans he⟩

theorem cellCost_ge (ι : Type*) [Fintype ι] (hp : 0 ≤ H) :
    H ≤ cellCost ι H := by
  apply le_mul_of_one_le_left hp
  exact (((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem cap_sum {α : Type*} [Fintype α] {c : α → ℝ} {r : ℝ}
    (hc : (Fintype.card α : ℝ) * H ≤ K) (hr : 0 ≤ r)
    (hp : ∀ i, c i ≤ H*r) : ∑ i, c i ≤ K*r := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hr

def costTable (μ : Measure X) [μ.IsAddHaarMeasure] (Ω : Set X)
    (s : Form X ι) (W : Coef X) (H ρ σ h A : ℝ) : Normal.Prices μ Ω s h A W where
  b := H * ρ
  d _ := A * (H * ρ)
  c _ := H * σ
  e _ := H * σ * (A + h)
  m _ := H
  r _ := H
  y _ := H

variable (a : Chart μ Ω s β) (φ W : Coef X) (hr : Normal.Reality a.frame W)
    (p : Margin H ρ σ τ η h A)
theorem Margin.cap0 (r : Margin H ρ σ τ η h A) : 0 ≤ H := r.basic.1
theorem Margin.capA (r : Margin H ρ σ τ η h A) : 0 ≤ A*H := mul_nonneg r.ha.le r.cap0
local notation "P" => (costTable μ Ω s W H ρ σ h A)
local notation "E" => (Normal.expansion a φ W hr (Margin.cap0 p) (Margin.capA p) P)

theorem model_costs :
    (∀ i, ((E).u i).c = H) ∧ (∀ i, ((E).v i).c = A*H) := by
  constructor
  · rintro (_|_) <;> rfl
  · rintro (b|_)
    · cases b <;> rfl
    · rfl

theorem real_costs :
    ∀ i, ((E).f i).c = Sum.elim (fun _ => |H*ρ|) (fun _ => |H*σ|) i := by
  rintro (i|i)
  · rfl
  · exact Normal.adj_cost (t := Normal.remainder (μ := μ) (Ω := Ω) s h A W i.1) i.2 _

theorem imag_costs :
    ∀ i, ((E).g i).c = Sum.elim (fun _ => |A*(H*ρ)|) (fun _ => |H*σ*(A+h)|) i := by
  rintro ((_|b)|i)
  · rfl
  · cases b <;> rfl
  · exact Normal.adj_cost (t := Normal.remainder (μ := μ) (Ω := Ω) s h A W i.1) i.2 _

theorem adjoint_costs :
    (∀ i, ((E).z i).c = H) ∧ (∀ i, ((E).y i).c = H) := by
  have eq := abs_of_nonneg p.basic.1
  constructor
  · rintro (⟨b,c⟩|i)
    · cases b <;> cases c <;> exact eq
    · exact (Normal.adj_cost (t := Normal.remainder (μ := μ) (Ω := Ω) s h A W i.1)
        i.2 H).trans eq
  · exact fun _ => eq

end
end OnePatch.Physical.Geometry

