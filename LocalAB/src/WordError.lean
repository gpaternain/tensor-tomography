import WordBracket

namespace OnePatch.Angular.Calculus
open Filter
noncomputable section

variable {Ω R D : Type*} [Ring R] [AddCommGroup D]
variable {C : Scale Ω R D} {Y : R} {L : Letters C Y}
    {g h : Grade} {P Q : R}

abbrev principal : Grade := (1,0,1,0)
abbrev remainder : Grade := (1,0,1,1)
abbrev skew : Grade := (0,1,0,1)
abbrev quadratic : Grade := (1,0,2,1)

def defect (S Y J A B : R) := bracket (S+A) (Y+J+B) - bracket S Y

/-- The full positive commutator error costs at most two normalized base
derivatives. The two M²/λ terms are estimated with the ratio bound. -/
theorem defect_bound {S J A B : R} (hs : Word L principal S) (hj : Word L skew J)
    (ha : Word L remainder A) (hb : Word L remainder B) :
    Bound C quadratic (defect S Y J A B) := by
  have e : defect S Y J A B = bracket S J + bracket S B +
      bracket A Y + bracket A J + bracket A B := by
    unfold defect bracket
    noncomm_ring
  rw [e]
  exact (((((hs.commute hj).raise (h := quadratic) (by unfold Raises; decide)).add
    ((hs.commute hb).raise (by unfold Raises; decide))).add
    (ha.commuteY.raise (by unfold Raises; decide))).add
    ((ha.commute hj).raise (by unfold Raises; decide))).add
    ((ha.commute hb).raise (by unfold Raises; decide))

def Paired (C : Scale Ω R D) (pair : Ω → D → D → ℝ) : Prop :=
  ∀ ω u v, |pair ω u v| ≤ C.n ω (-1) 0 (-1) u * C.n ω 0 0 1 v

theorem Bound.vanish (hp : Bound C g P) (b j t : ℤ) (ht : t ≤ 1)
    (ht' : -1 ≤ t - g.2.2.1) (h : g.2.2.2 = 1) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ω in C.along, ∀ v,
      C.n ω (b-g.1) (j-g.2.1) (t-g.2.2.1) (C.act ω P v) ≤ δ * C.n ω b j t v := by
  obtain ⟨K,_,f⟩ := hp b j t ht ht'
  have hlim : Tendsto (fun ω => K*C.size ω) C.along (nhds 0) := by
    simpa using C.small.const_mul K
  filter_upwards [f,hlim.eventually (gt_mem_nhds hd)] with ω a e
  intro v
  apply (a v).trans
  rw [h,pow_one]
  exact mul_le_mul_of_nonneg_right (le_of_lt e) (C.nn ..)

/-- Both estimates with the same threshold, simultaneously for all tests. -/
theorem errors {S J A B : R} {pair : Ω → D → D → ℝ} (hp : Paired C pair)
    (hs : Word L principal S) (hj : Word L skew J)
    (ha : Word L remainder A) (hb : Word L remainder B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ω in C.along, ∀ v,
      C.n ω (-1) 0 0 (C.act ω A v) ≤ δ * C.n ω 0 0 1 v ∧
      |pair ω (C.act ω (defect S Y J A B) v) v| ≤ δ * C.n ω 0 0 1 v ^ 2 := by
  filter_upwards [ha.bound.vanish 0 0 1 (by decide) (by decide) rfl hd,
    (defect_bound hs hj ha hb).vanish 0 0 1 (by decide) (by decide) rfl hd] with ω a d
  intro v
  refine ⟨a v, (hp ..).trans ?_⟩
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (d v) (C.nn ..)

end
end OnePatch.Angular.Calculus
