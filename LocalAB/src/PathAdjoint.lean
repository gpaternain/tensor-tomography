import PathOrdered

/-! With zero shift, every path containing a differentiated multiplier
has the same cap as the input, times one factor h. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D : Set X} {T : X} {K h : ℝ} {b : Coef X}

theorem path_adjoint (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : T ∈ D)
    (hb : Jet Ω D 7 b K) {n : ℕ} (hn : n ≤ 3) (p : Normal.Path n) :
    Jet Ω D (7-n) (Normal.coeff h (dc T) 0 b p) K ∧
    (p ≠ (fun _ => true) → Jet Ω D (7-n) (Normal.coeff h (dc T) 0 b p) (h*K)) := by
  induction n with
  | zero =>
    refine ⟨hb,?_⟩
    exact fun he => (he (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    obtain ⟨ha,hs⟩ := ih (by omega) (Fin.tail p)
    have hk : 7-(n+1) ≤ 7-n := by omega
    rw [Normal.coeff]
    split
    · rename_i hp
      exact ⟨ha.lower hk, fun he => (hs (fun e => he (tail_top hp e))).lower hk⟩
    · rw [Normal.step,zero_mul,zero_add]
      have hm := ((ha.lower (show 7-(n+1)+1 ≤ 7-n by omega)).deriv ht).scaleI hh
      exact ⟨hm.mono (mul_le_of_le_one_left hb.pos hh'), fun _ => hm⟩

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsAddHaarMeasure]
  {p : Term (coord μ Ω T) h}

theorem adjoint_coefficient (i : Bool × Normal.Path p.n) (c : ℝ) :
    (Normal.adjTerm p i c).a = Normal.coeff h (dc T) 0
      (if i.1 then Normal.conjugate p.a else (-I*(h:ℂ)) • p.X.d (Normal.conjugate p.a)) i.2 := by
  unfold Normal.adjTerm
  dsimp only
  split <;> rfl

theorem adjoint_bounds (hh : 0 ≤ h) (hh' : h ≤ 1) (ht : T ∈ D) (hn : p.n ≤ 3)
    (hb : Jet Ω D 8 p.a K) (hd : p.X.d = 0 ∨ ∃ x ∈ D, p.X.d = dc x)
    (i : Bool × Normal.Path p.n) (c : ℝ) :
    Jet Ω D 4 (Normal.adjTerm p i c).a K ∧
    (i ≠ Normal.top p.n → Jet Ω D 4 (Normal.adjTerm p i c).a (h*K)) := by
  rw [adjoint_coefficient]
  have hk : 4 ≤ 7-p.n := by omega
  rcases i with ⟨a,j⟩
  cases a
  · simp only [Bool.false_eq_true,if_false]
    have h₁ : Jet Ω D 7 (p.X.d (Normal.conjugate p.a)) K := by
      rcases hd with he|⟨x,hx,he⟩
      · rw [he,LinearMap.zero_apply]
        exact (Jet.zero Ω D 7).mono hb.pos
      · rw [he]
        exact hb.conj.deriv hx
    have hr := (path_adjoint hh hh' ht (h₁.scaleI hh) hn j).1.lower hk
    exact ⟨hr.mono (mul_le_of_le_one_left hb.pos hh'),fun _ => hr⟩
  · simp only [if_true]
    obtain ⟨he,hj⟩ := path_adjoint hh hh' ht (hb.conj.lower (by decide)) hn j
    refine ⟨he.lower hk,fun hs => (hj ?_).lower hk⟩
    intro eq
    exact hs (congrArg (fun q => (true,q)) eq)

end
end OnePatch.Physical.Geometry
