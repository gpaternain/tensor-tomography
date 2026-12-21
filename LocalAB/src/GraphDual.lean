import GraphNorm

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
variable [StarRing R] {ι : Type*} [Fintype ι] {X : ι → R}
    {d : ℤ} {s : ℕ}

theorem Graph.negative (G : Graph C X) (H : Dual C)
    (h : Vertical C d s (star P)) (hx : ∀ i, Vertical C d s (bracket (X i) (star P)))
    (b j : ℤ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ω in C.along, ∀ v,
      C.n ω b (j-d) (-1) (C.act ω P v) ≤ K * C.size ω ^ s * C.n ω b j (-1) v := by
  obtain ⟨K,hK,f⟩ := G.positive h hx (-1-b) (-(j-d))
  refine ⟨K,hK,?_⟩
  filter_upwards [f] with ω hω
  intro v
  apply H.norming ω _ _ _ _ _ le_rfl (by decide)
    (mul_nonneg (mul_nonneg hK (pow_nonneg (C.pos ω) _)) (C.nn ..))
  intro w
  have e := H.adj ω (star P) v w
  rw [star_star] at e
  rw [e,neg_neg]
  refine (H.cauchy ω b j (-1) v _ le_rfl (by decide)).trans ?_
  have a := hω w
  rw [show -(j-d)-d = -j by omega] at a
  rw [neg_neg]
  exact (mul_le_mul_of_nonneg_left a (C.nn ..)).trans_eq (by ring)

theorem Graph.coefficient (G : Graph C X) (H : Dual C)
    (p : Vertical C d s P) (px : ∀ i, Vertical C d s (bracket (X i) P))
    (a : Vertical C d s (star P)) (ax : ∀ i, Vertical C d s (bracket (X i) (star P))) :
    Bound C (cGrade d s) P := by
  intro b j t ht ht'
  simp only [cGrade,sub_zero,Nat.cast_zero] at ht' ⊢
  rcases (show t = -1 ∨ t = 0 ∨ t = 1 by omega) with rfl|rfl|rfl
  · exact G.negative H a ax _ _
  · exact p _ _
  · exact G.positive p px _ _

end
end OnePatch.Angular.Calculus
