import OpScale

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]

/-- The second inequality pays for one extra M using one λ.
The fourth allows discarding small factors only after taking a tail. -/
def Raises (g h : Grade) : Prop :=
  g.2.1 ≤ h.2.1 ∧ g.1 + g.2.1 ≤ h.1 + h.2.1 ∧
  g.2.2.1 ≤ h.2.2.1 ∧ h.2.2.2 ≤ g.2.2.2

theorem Raises.shift {g h : Grade} (e : Raises g h) (k : Grade) :
    Raises (g+k) (h+k) := by
  simp only [Raises, Prod.snd_add, Prod.fst_add] at *
  omega

theorem Scale.compare (C : Scale Ω R D) (ω : Ω) {b b' j j' t t' : ℤ}
    (hj : j ≤ j') (hs : b+j ≤ b'+j') (ht : t ≤ t') (x : D) :
    C.n ω b j t x ≤ C.n ω b' j' t' x := by
  have m : Monotone (fun i : ℤ => C.n ω (b+j-i) i t x) := by
    apply monotone_int_of_le_succ
    intro i
    simpa only [sub_add_cancel, show b+j-(i+1)+1 = b+j-i by omega, add_sub_cancel_right]
      using C.ratio ω (b+j-(i+1)) (i+1) t x
  have p : Monotone (fun i : ℤ => C.n ω i j' t x) :=
    monotone_int_of_le_succ fun i => by simpa using C.mass ω (i+1) j' t x
  have q : Monotone (fun i : ℤ => C.n ω b' j' i x) :=
    monotone_int_of_le_succ fun i => by simpa using C.base ω b' j' (i+1) x
  have r := m hj
  simp only [add_sub_cancel_right] at r
  exact r.trans ((p (show b+j-j' ≤ b' by omega)).trans (q ht))

theorem Bound.raise {C : Scale Ω R D} {g h : Grade} {P : R}
    (hp : Bound C g P) (e : Raises g h) : Bound C h P := by
  unfold Raises at e
  intro b j t ht ht'
  obtain ⟨K,hK,f⟩ := hp b j t ht (by omega)
  refine ⟨K,hK,?_⟩
  filter_upwards [f, C.small.eventually (gt_mem_nhds zero_lt_one)] with ω hω hsmall
  intro v
  refine (C.compare ω (b := b-h.1) (b' := b-g.1) (t' := t-g.2.2.1) (show j-h.2.1 ≤ j-g.2.1 by omega)
    (show b-h.1+(j-h.2.1) ≤ b-g.1+(j-g.2.1) by omega) (by omega) _).trans ?_
  exact (hω v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (C.pos ω) (le_of_lt hsmall) e.2.2.2) hK) (C.nn ..))

end
end OnePatch.Angular.Calculus
