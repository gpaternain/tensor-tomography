import WordStar
import BasicLetters

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

variable {ι : Type*} [Fintype ι]

/-- Horizontal first derivatives. Upper and lower estimates hold for the
square root of the sum of squares, even when ι is empty. -/
structure Graph (C : Scale Ω R D) (X : ι → R) : Prop where
  upper : ∀ ω b j v, C.n ω b j 1 v ≤ C.n ω b j 0 v +
      ∑ i, C.n ω b (j-1) 0 (C.act ω (X i) v)
  lower : ∀ ω b j v i, C.n ω b (j-1) 0 (C.act ω (X i) v) ≤ C.n ω b j 1 v

def Vertical (C : Scale Ω R D) (d : ℤ) (s : ℕ) (P : R) : Prop :=
  ∀ b j : ℤ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ω in C.along, ∀ v,
    C.n ω b (j-d) 0 (C.act ω P v) ≤ K * C.size ω ^ s * C.n ω b j 0 v

variable {d : ℤ} {s : ℕ} {X : ι → R}

theorem Graph.positive (G : Graph C X)
    (h : Vertical C d s P) (hx : ∀ i, Vertical C d s (bracket (X i) P)) (b j : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ω in C.along, ∀ v,
      C.n ω b (j-d) 1 (C.act ω P v) ≤ K * C.size ω ^ s * C.n ω b j 1 v := by
  obtain ⟨K,hK,f⟩ := h b j
  obtain ⟨A,hA,a⟩ := h b (j-1)
  choose B hB r using fun i => hx i b (j-1)
  refine ⟨K+∑ i, (A+B i), add_nonneg hK (Finset.sum_nonneg fun i _ => add_nonneg hA (hB i)),?_⟩
  filter_upwards [f,a,eventually_all.mpr r] with ω fω aω rω
  intro v
  have z : C.n ω b j 0 v ≤ C.n ω b j 1 v := by simpa using C.base ω b j 1 v
  refine (G.upper ..).trans ?_
  rw [add_mul,add_mul,Finset.sum_mul,Finset.sum_mul]
  refine add_le_add ((fω v).trans (mul_le_mul_of_nonneg_left z
    (mul_nonneg hK (pow_nonneg (C.pos _) _)))) (Finset.sum_le_sum fun i _ => ?_)
  have eq : C.act ω (X i) (C.act ω P v) = C.act ω P (C.act ω (X i) v) +
      C.act ω (bracket (X i) P) v := by
    rw [← show C.act ω (X i*P) v = _ from
      (show C.act ω (X i*P) v = C.act ω (X i) (C.act ω P v) by rw [map_mul]; rfl)]
    have hi : X i*P = P*X i + bracket (X i) P := by unfold bracket; abel
    conv => lhs; rw [hi,map_add,map_mul]
    rfl
  rw [eq, show j-d-1 = j-1-d by omega,add_mul,add_mul]
  refine (C.tri ..).trans (add_le_add ((aω _).trans (mul_le_mul_of_nonneg_left
      (G.lower ω b j v i) (mul_nonneg hA (pow_nonneg (C.pos _) _)))) ?_)
  exact (rω i v).trans (mul_le_mul_of_nonneg_left ((C.freq ω b j 0 v).trans z)
    (mul_nonneg (hB i) (pow_nonneg (C.pos _) _)))

end
end OnePatch.Angular.Calculus
