import WordInverse

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

/-- Two versions of an expression, before and after conjugation. -/
structure Change (L : Letters C Y) (g : Grade) (P U : R) : Prop where
  initial : Word L g P
  diff : Word L (g+tiny) (U-P)

variable {U V : R}

theorem Change.final (c : Change L g P U) : Word L g U := by
  have e : Raises (g+tiny) g := by
    simp [Raises, tiny]
  have r := (c.diff.raise e).add c.initial
  rwa [sub_add_cancel] at r

theorem Word.fixed (p : Word L g P) : Change L g P P :=
  ⟨p, by rw [sub_self]; exact .zero _⟩

theorem Change.raise (c : Change L g P U) (e : Raises g h) : Change L h P U :=
  ⟨c.initial.raise e, c.diff.raise (e.shift tiny)⟩

theorem Change.add (c : Change L g P U) (d : Change L g Q V) :
    Change L g (P+Q) (U+V) := by
  refine ⟨c.initial.add d.initial, ?_⟩
  rw [show U+V-(P+Q) = U-P+(V-Q) by abel]
  exact c.diff.add d.diff

theorem Change.neg (c : Change L g P U) : Change L g (-P) (-U) := by
  refine ⟨c.initial.neg, ?_⟩
  rw [show -U- -P = -(U-P) by abel]
  exact c.diff.neg

theorem Change.mul (c : Change L g P U) (d : Change L h Q V) :
    Change L (g+h) (P*Q) (U*V) := by
  refine ⟨c.initial.mul d.initial,?_⟩
  rw [show U*V-P*Q = (U-P)*V + P*(V-Q) by noncomm_ring]
  have a := c.diff.mul d.final
  have b := c.initial.mul d.diff
  rw [add_right_comm] at a
  rw [← add_assoc] at b
  exact a.add b

theorem Change.fraction {z : R} (c : Change L denom P U)
    (e : P*Q = 1) (f : Q*P = 1) (e' : U*V = 1) (f' : V*U = 1)
    (hq : Bound C resol Q) (hz : ∀ x, z*x = x*z) (w : Bound C g (z*Q)) :
    Change L g (z*Q) (z*V) := by
  have a := c.initial.perturb f e' f' hq c.diff
  have r := c.initial.fraction e f hz hq w
  exact ⟨r,Word.weighted_diff f e' r c.diff a⟩

theorem Change.inverse (c : Change L denom P U)
    (e : P*Q = 1) (f : Q*P = 1) (e' : U*V = 1) (f' : V*U = 1)
    (hq : Bound C resol Q) : Change L resol Q V := by
  simpa using c.fraction (z := 1) (g := resol) e f e' f' hq (fun x => by simp)
    (by simpa using hq)

end
end OnePatch.Angular.Calculus
