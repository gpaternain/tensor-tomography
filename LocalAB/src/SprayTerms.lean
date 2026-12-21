import RatioWords

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

abbrev hbGrade : Grade := (0,2,1,0)

/-- The same perturbation of B and T is allowed. No estimate on the
conjugated inverses is required in these input data. -/
structure FractionData (L : Letters C Y) (z : R) (r r' : Rational R) : Prop where
  mass₀ : r.m = 8 + r.u
  mass₁ : r'.m = 8 + r'.u
  num₀ : r.u = z*r.t
  num₁ : r'.u = z*r'.t
  central : ∀ x, z*x = x*z
  B : ∃ b b', Change L denom b b' ∧ b*r.b = 1 ∧ r.b*b = 1 ∧ b'*r'.b = 1 ∧ r'.b*b' = 1
  T : ∃ t t', Change L denom t t' ∧ t*r.t = 1 ∧ r.t*t = 1 ∧ t'*r'.t = 1 ∧ r'.t*t' = 1
  b : Bound C resol r.b
  t : Bound C resol r.t
  u : Bound C mass r.u

variable {r r' : Rational R} {z : R}

theorem Word.nat (L : Letters C Y) (n : ℕ) : Word L 0 (n : R) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact .zero _
  | succ n ih => rw [Nat.cast_succ]; exact ih.add .one

theorem FractionData.bounds (a : FractionData L z r r') :
    Change L mass r.m r'.m ∧ Change L resol r.b r'.b ∧ RationalBounds L r' := by
  obtain ⟨b,b',B,B₁,B₂,B₃,B₄⟩ := a.B
  obtain ⟨t,t',T,T₁,T₂,T₃,T₄⟩ := a.T
  have ub := B.inverse B₁ B₂ B₃ B₄ a.b
  have ut := T.inverse T₁ T₂ T₃ T₄ a.t
  have uz : Change L mass r.u r'.u := by
    rw [a.num₀,a.num₁]
    exact T.fraction T₁ T₂ T₃ T₄ a.t a.central (a.num₀ ▸ a.u)
  have eight : Word L mass 8 :=
    (show Word L 0 8 by simpa using Word.nat L 8).raise (by unfold Raises; decide)
  have um : Change L mass r.m r'.m := by
    rw [a.mass₀,a.mass₁]
    exact eight.fixed.add uz
  exact ⟨um,ub,um.final,uz.final,ub.final,ut.final⟩

def transportSymbol (r : Rational R) (K : R) := -(r.m*K*r.b)

theorem FractionData.transport (a : FractionData L z r r') (h : Change L hbGrade P Q) :
    Change L principal (transportSymbol r P) (transportSymbol r' Q) :=
  ((a.bounds.1.mul h).mul a.bounds.2.1).neg

/-- The coefficient, including χ, precedes the rational multiplier.
The trailing derivative may be the identity in an order zero term. -/
inductive Correction (L : Letters C Y) (r : Rational R) : R → Prop where
  | zero : Correction L r 0
  | add {u v} : Correction L r u → Correction L r v → Correction L r (u+v)
  | first {a i d} : Word L tiny a → Word L orderOne d → Word L orderOne i →
      Correction L r (a*r.first i*d)
  | second {a i j ij d} : Word L tiny a → Word L orderOne d → Word L orderOne i →
      Word L orderOne j → Word L 0 ij → Correction L r (a*r.second i j ij*d)
  | third {a i j k ij ik jk d} : Word L tiny a → Word L orderOne d → Word L orderOne i →
      Word L orderOne j → Word L orderOne k → Word L 0 ij → Word L 0 ik → Word L 0 jk →
      Correction L r (a*r.third i j k ij ik jk*d)

theorem Correction.estimate (f : Correction L r P) (a : RationalBounds L r) :
    Word L remainder P := by
  have aux {x y d : R} (b : Word L tiny x) (q : Word L quotient y)
      (c : Word L orderOne d) : Word L remainder (x*y*d) :=
    ((b.mul q).mul c).raise (by unfold Raises; decide)
  induction f with
  | zero => exact .zero _
  | add _ _ i j => exact i.add j
  | first b d i => exact aux b (a.first i) d
  | second b d i j ij => exact aux b (a.second i j ij) d
  | third b d i j k ij ik jk => exact aux b (a.third i j k ij ik jk) d

end
end OnePatch.Angular.Calculus
