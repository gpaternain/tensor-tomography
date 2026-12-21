import WordRules

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

theorem Word.commuteAlong (hp : Word L g P) (x : R) (k : Grade)
    (ha : ∀ {h Q}, L.atom h Q → Bound C (h+k) (bracket Q x)) :
    Bound C (g+k) (bracket P x) := by
  induction hp with
  | letter h => exact ha h
  | one => simp only [bracket, one_mul, mul_one, sub_self]; exact Bound.zero _ _
  | zero _ => simp only [bracket, zero_mul, mul_zero, sub_self]; exact Bound.zero _ _
  | @add g a b _ _ f r =>
    rw [show bracket (a+b) x = bracket a x + bracket b x by unfold bracket; noncomm_ring]
    exact f.add r
  | @neg g a _ f =>
    rw [show bracket (-a) x = -bracket a x by unfold bracket; noncomm_ring]
    exact f.neg
  | @mul g h a b A B f r =>
    rw [show bracket (a*b) x = a*bracket b x + bracket a x*b by unfold bracket; noncomm_ring]
    have l := A.bound.mul r
    have m := f.mul B.bound
    rw [← add_assoc] at l
    rw [add_right_comm g k h] at m
    exact l.add m
  | raise _ e f => exact f.raise (e.shift k)
  | @fraction g a b z _ h₁ h₂ hz u v f =>
    rw [bracket_fraction h₁ h₂ hz]
    have w := ((v.mul f).mul u).neg
    rwa [add_assoc g, add_right_comm denom k resol,
      show denom+resol = 0 by decide, zero_add] at w

theorem Word.commuteY (hp : Word L g P) : Bound C (g+drift) (bracket P Y) :=
  hp.commuteAlong Y drift L.move

theorem Word.commute (hp : Word L g P) (hq : Word L h Q) :
    Bound C (g+h+gain) (bracket P Q) := by
  rw [add_assoc]
  apply hp.commuteAlong
  intro i a A
  have e := hq.commuteAlong a (i+gain) (by
    intro j b B
    rw [← add_assoc]
    exact L.pair B A)
  rw [← add_assoc, add_comm h i, add_assoc] at e
  rw [show bracket a Q = -bracket Q a by unfold bracket; rw [neg_sub]]
  exact e.neg

end
end OnePatch.Angular.Calculus
