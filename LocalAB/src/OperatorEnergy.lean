import WordError
import WordStar

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The test space itself can carry the real L² inner product, without
completion. All adjoint identities are on this domain. -/
theorem energy {C : Scale Ω R H} {Y S J A B : R} {L : Letters C Y}
    (hs : Word L principal S) (hj : Word L skew J)
    (ha : Word L remainder A) (hb : Word L remainder B)
    (hp : Paired C (fun _ u v => ⟪u,v⟫))
    (hsa : ∀ ω v w, ⟪C.act ω (S+A) v,w⟫ = ⟪v,C.act ω (S+A) w⟫)
    (hsk : ∀ ω v w, ⟪C.act ω (Y+J+B) v,w⟫ = -⟪v,C.act ω (Y+J+B) w⟫) :
    ∀ᶠ ω in C.along, ∀ v (N : ℕ) (p : ℝ),
      (C.n ω 0 0 1 v ^ 2 / 2 - (8 + (N:ℝ)) / 2 * p ^ 2 ≤
        ‖C.act ω (S+A) v‖ ^ 2 + 8 * C.n ω (-1) 0 0 (C.act ω A v) ^ 2 +
        ⟪C.act ω (bracket S Y) v,v⟫) →
      C.n ω 0 0 1 v ^ 2 ≤ 4 * ‖C.act ω (S+A+(Y+J+B)) v‖ ^ 2 +
        2 * (8 + (N:ℝ)) * p ^ 2 := by
  filter_upwards [errors hp hs hj ha hb (δ := 1/8) (by norm_num)] with ω h
  intro v N p hm
  obtain ⟨e,f⟩ := h v
  have e' := pow_le_pow_left₀ (C.nn ..) e 2
  have f' := (abs_le.mp f).1
  have act_sub (x y : R) : C.act ω (x-y) v = C.act ω x v - C.act ω y v := by
    rw [map_sub]
    rfl
  unfold defect at f'
  rw [act_sub,inner_sub_left] at f'
  have s := split_energy _ _ (hsa ω) (hsk ω) v
  have d : C.act ω (bracket (S+A) (Y+J+B)) v =
      C.act ω (S+A) (C.act ω (Y+J+B) v) - C.act ω (Y+J+B) (C.act ω (S+A) v) := by
    rw [bracket,act_sub,map_mul,map_mul]
    rfl
  rw [← d] at s
  rw [show C.act ω (S+A+(Y+J+B)) v = C.act ω (S+A) v + C.act ω (Y+J+B) v by
    rw [map_add]; rfl, s]
  linarith only [hm,e',f',sq_nonneg ‖C.act ω (Y+J+B) v‖]

end
end OnePatch.Angular.Calculus
