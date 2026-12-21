import Angular
import Mathlib.Tactic.NoncommRing

/-! Parameter-dependent estimates on a common invariant test space.
An index (b,j,t) denotes M^(b+1/2) λ^j ⟨ξ/λ⟩^t.  Only -1 ≤ t ≤ 1
is used. The filter allows the lower bound on A to depend on fixed indices. -/
namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]

abbrev Grade := ℤ × ℤ × ℕ × ℕ

structure Scale (Ω R D : Type*) [Ring R] [AddCommGroup D] where
  along : Filter Ω
  act : Ω → R →+* AddMonoid.End D
  size : Ω → ℝ
  small : Tendsto size along (nhds 0)
  pos : ∀ ω, 0 ≤ size ω
  n : Ω → ℤ → ℤ → ℤ → D → ℝ
  nn : ∀ ω b j t x, 0 ≤ n ω b j t x
  zero : ∀ ω b j t, n ω b j t 0 = 0
  tri : ∀ ω b j t x y, n ω b j t (x + y) ≤ n ω b j t x + n ω b j t y
  neg : ∀ ω b j t x, n ω b j t (-x) = n ω b j t x
  base : ∀ ω b j t x, n ω b j (t-1) x ≤ n ω b j t x
  freq : ∀ ω b j t x, n ω b (j-1) t x ≤ n ω b j t x
  mass : ∀ ω b j t x, n ω (b-1) j t x ≤ n ω b j t x
  ratio : ∀ ω b j t x, n ω (b+1) (j-1) t x ≤ n ω b j t x

def Bound (C : Scale Ω R D) (g : Grade) (P : R) : Prop :=
  ∀ b j t : ℤ, t ≤ 1 → -1 ≤ t - g.2.2.1 →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ ω in C.along, ∀ v,
    C.n ω (b-g.1) (j-g.2.1) (t-g.2.2.1) (C.act ω P v) ≤
      K * C.size ω ^ g.2.2.2 * C.n ω b j t v

namespace Bound
variable {C : Scale Ω R D} {g h : Grade} {P Q : R}

theorem zero (C : Scale Ω R D) (g : Grade) : Bound C g 0 := by
  intro b j t _ _
  exact ⟨0, le_rfl, Eventually.of_forall fun ω v => by simp [C.zero]⟩

theorem one (C : Scale Ω R D) : Bound C 0 1 := by
  intro b j t _ _
  exact ⟨1, zero_le_one, Eventually.of_forall fun ω v => by simp⟩

theorem neg (hP : Bound C g P) : Bound C g (-P) := by
  intro b j t ht ht'
  obtain ⟨K,hK,h⟩ := hP b j t ht ht'
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with ω hω
  intro v
  rw [map_neg]
  exact (C.neg ω _ _ _ (C.act ω P v)).le.trans (hω v)

theorem add (hP : Bound C g P) (hQ : Bound C g Q) : Bound C g (P+Q) := by
  intro b j t ht ht'
  obtain ⟨K,hK,h⟩ := hP b j t ht ht'
  obtain ⟨L,hL,k⟩ := hQ b j t ht ht'
  refine ⟨K+L, add_nonneg hK hL,?_⟩
  filter_upwards [h,k] with ω hω kω
  intro v
  rw [map_add, add_mul, add_mul]
  exact (C.tri ω _ _ _ (C.act ω P v) (C.act ω Q v)).trans (add_le_add (hω v) (kω v))

theorem sub (hP : Bound C g P) (hQ : Bound C g Q) : Bound C g (P-Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

theorem mul (hP : Bound C g P) (hQ : Bound C h Q) : Bound C (g+h) (P*Q) := by
  intro b j t ht ht'
  simp only [Prod.snd_add, Prod.fst_add, Nat.cast_add] at ht' ⊢
  obtain ⟨L,hL,k⟩ := hQ b j t ht (by omega)
  obtain ⟨K,hK,f⟩ := hP (b-h.1) (j-h.2.1) (t-h.2.2.1) (by omega) (by omega)
  refine ⟨K*L,mul_nonneg hK hL,?_⟩
  filter_upwards [f,k] with ω hω kω
  intro v
  rw [map_mul, add_comm g.1, add_comm g.2.1,
      add_comm (g.2.2.1 : ℤ), ← sub_sub, ← sub_sub, ← sub_sub, pow_add]
  refine (hω (C.act ω Q v)).trans ?_
  refine (mul_le_mul_of_nonneg_left (kω v) (mul_nonneg hK (pow_nonneg (C.pos ω) _))).trans_eq ?_
  ring
end Bound

end
end OnePatch.Angular.Calculus
