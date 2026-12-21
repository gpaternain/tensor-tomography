import OpScale

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
open Topology

/-- Choose ε first, then the smooth weight, then A. All positive integers
N are quantified at the end. The admissible choices of weight can depend
on ε. -/
structure Setting (Ψ : ℝ → Type*) where
  radius : ℝ
  weight : Ψ radius
  A : ℝ
  N : ℕ
  positive : 0 < radius
  large : 9 ≤ A
  count : 1 ≤ N

namespace Setting
variable {Ψ : ℝ → Type*}

def tail (Ψ : ℝ → Type*) : Filter (Setting Ψ) where
  sets := {S | ∃ r : ℝ, 0 < r ∧ ∀ ε, 0 < ε → ε < r → ∀ ψ : Ψ ε,
    ∃ a : ℝ, ∀ A, a ≤ A → ∀ N, ∀ h : 0 < ε, ∀ hA : 9 ≤ A, ∀ hN : 1 ≤ N,
      (⟨ε,ψ,A,N,h,hA,hN⟩ : Setting Ψ) ∈ S}
  univ_sets := ⟨1,one_pos, fun _ _ _ _ => ⟨9, fun _ _ _ _ _ _ => Set.mem_univ _⟩⟩
  sets_of_superset := by
    rintro S T ⟨r,h,f⟩ hST
    refine ⟨r,h,?_⟩
    intro ε hp hr ψ
    obtain ⟨a,u⟩ := f ε hp hr ψ
    exact ⟨a,fun A hA N g k n => hST (u A hA N g k n)⟩
  inter_sets := by
    rintro S T ⟨r,h,f⟩ ⟨q,k,g⟩
    refine ⟨min r q, lt_min h k, ?_⟩
    intro ε hp hr ψ
    obtain ⟨a,u⟩ := f ε hp (lt_min_iff.mp hr).1 ψ
    obtain ⟨b,v⟩ := g ε hp (lt_min_iff.mp hr).2 ψ
    exact ⟨max a b, fun A hA N l m n =>
      ⟨u A (max_le_iff.mp hA).1 N l m n, v A (max_le_iff.mp hA).2 N l m n⟩⟩

theorem tends : Tendsto radius (tail Ψ) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  refine ⟨r,hr,fun ε hp h _ => ⟨9,fun A _ N e a n => ?_⟩⟩
  change dist ε 0 < r
  rwa [Real.dist_eq,sub_zero,abs_of_pos hp]

theorem uniform {p : Setting Ψ → Prop} (h : ∀ᶠ w in tail Ψ, p w) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε, ∀ he : 0 < ε, ε < r → ∀ ψ : Ψ ε,
      ∃ a : ℝ, 9 ≤ a ∧ ∀ A, a ≤ A → ∀ N, ∀ hn : 1 ≤ N,
        ∀ hA : 9 ≤ A, p ⟨ε,ψ,A,N,he,hA,hn⟩ := by
  obtain ⟨r,h,f⟩ := h
  refine ⟨r,h,?_⟩
  intro ε he hε ψ
  obtain ⟨a,g⟩ := f ε he hε ψ
  exact ⟨max 9 a,le_max_left _ _, fun A ha N hn hA => g A (max_le_iff.mp ha).2 N he hA hn⟩

theorem absorb_cutoff (K : ∀ ε, Ψ ε → ℝ) :
    ∀ᶠ w in tail Ψ, K w.radius w.weight / w.A ≤ w.radius := by
  refine ⟨1,one_pos,fun ε h _ ψ => ⟨K ε ψ / ε,fun A ha N g k n => ?_⟩⟩
  change K ε ψ / A ≤ ε
  rw [div_le_iff₀ (by linarith : 0 < A),mul_comm]
  exact (div_le_iff₀ h).mp ha

end Setting

end
end OnePatch.Angular.Calculus
