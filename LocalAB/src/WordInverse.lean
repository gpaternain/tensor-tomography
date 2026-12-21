import WordRules

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

/-- The inverse is already defined on the invariant test space. Its
uniform estimate follows by absorption, so completeness of a realization
at each weighted index is unnecessary. -/
theorem perturbed_bound {U V : R} (h₁ : Q*P = 1) (h₂ : U*V = 1)
    (hq : Bound C resol Q) (he : Bound C (denom+tiny) (U-P)) :
    Bound C resol V := by
  have eq : V = Q - Q*(U-P)*V := by
    rw [mul_sub, h₁, sub_mul, mul_assoc, h₂, mul_one, one_mul, sub_sub_cancel]
  have small : Bound C tiny (Q*(U-P)) := by
    have r := hq.mul he
    rwa [← add_assoc, show resol + denom = 0 by decide, zero_add] at r
  intro b j t ht ht'
  change -1 ≤ t - (0 : ℕ) at ht'
  obtain ⟨K,hK,f⟩ := hq b j t ht ht'
  obtain ⟨A,_,r⟩ := small (b-resol.1) (j-resol.2.1) t ht ht'
  have hlim : Tendsto (fun ω => A*C.size ω) C.along (nhds 0) := by
    simpa using C.small.const_mul A
  refine ⟨2*K,by positivity,?_⟩
  filter_upwards [f,r,hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with ω fω rω sω
  intro v
  have ev : C.act ω V v = C.act ω Q v + -(C.act ω (Q*(U-P)) (C.act ω V v)) := by
    conv => lhs; rw [eq, sub_eq_add_neg, map_add, map_neg, map_mul]
    rfl
  have a := C.tri ω (b-resol.1) (j-resol.2.1) t (C.act ω Q v)
    (-(C.act ω (Q*(U-P)) (C.act ω V v)))
  rw [← ev, C.neg] at a
  have r' := rω (C.act ω V v)
  have f' := fω v
  simp only [tiny, resol, Nat.cast_zero, sub_zero, pow_one, pow_zero, mul_one] at r' f' ⊢
  have z := mul_le_mul_of_nonneg_right (le_of_lt (show A*C.size ω < 1/2 from sω))
    (C.nn ω (b-resol.1) (j-resol.2.1) t (C.act ω V v))
  simp only [resol,sub_zero] at a z
  linarith only [a,r',f',z]

theorem inverse_diff {U V : R} (h₁ : Q*P = 1) (h₂ : U*V = 1) (z : R) :
    z*V-z*Q = -(z*Q*(U-P)*V) := by
  rw [mul_sub, mul_assoc z Q P, h₁, mul_one, sub_mul, mul_assoc (z*Q) U V, h₂, mul_one, neg_sub]

theorem Word.perturb {U V : R} (hp : Word L denom P) (h₁ : Q*P = 1)
    (h₂ : U*V = 1) (h₃ : V*U = 1)
    (hq : Bound C resol Q) (he : Word L (denom+tiny) (U-P)) :
    Word L resol V := by
  have hu := (he.raise (h := denom) (by unfold Raises; decide)).add hp
  rw [sub_add_cancel] at hu
  exact hu.inverse h₂ h₃ (perturbed_bound h₁ h₂ hq he.bound)

theorem Word.weighted_diff {U V z : R} (h₁ : Q*P = 1) (h₂ : U*V = 1)
    (hz : Word L g (z*Q)) (he : Word L (denom+tiny) (U-P))
    (hv : Word L resol V) : Word L (g+tiny) (z*V-z*Q) := by
  rw [inverse_diff h₁ h₂]
  have w := ((hz.mul he).mul hv).neg
  rwa [add_assoc g, add_right_comm denom tiny resol,
    show denom+resol = 0 by decide, zero_add] at w

end
end OnePatch.Angular.Calculus
