import JetCore

namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω D D' : Set X} {s : Form X ι} {β : ι → X} {w f g : Coef X}
  {n m : ℕ} {x : X} {K L : ℝ}


theorem Jet.add (p : Jet Ω D n f K) (q : Jet Ω D n g L) : Jet Ω D n (f+g) (K+L) := by
  induction n generalizing f g with
  | zero =>
    exact of_zero (add_nonneg p.pos q.pos) (fun y hy => (norm_add_le (f.val y) (g.val y)).trans
      (add_le_add (p.size y hy) (q.size y hy)))
  | succ n ih =>
    refine of_succ (add_nonneg p.pos q.pos) (fun y hy => (norm_add_le (f.val y) (g.val y)).trans
      (add_le_add (p.size y hy) (q.size y hy))) ?_
    intro y hy
    rw [map_add]
    exact ih (p.deriv hy) (q.deriv hy)

theorem Jet.scale (p : Jet Ω D n f K) (z : ℂ) : Jet Ω D n (z • f) (‖z‖*K) := by
  have aux {n : ℕ} {a : Coef X} (p : Jet Ω D n a K) : sizeOn Ω (z • a) (‖z‖*K) := by
    intro y hy
    change ‖z * a.val y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (p.size y hy) (norm_nonneg _)
  induction n generalizing f with
  | zero => exact of_zero (mul_nonneg (norm_nonneg _) p.pos) (aux p)
  | succ n ih =>
    refine of_succ (mul_nonneg (norm_nonneg _) p.pos) (aux p) ?_
    intro y hy
    rw [map_smul]
    exact ih (p.deriv hy)

theorem Jet.realScale (p : Jet Ω D n f K) (a : ℝ) (ha : 0 ≤ a) :
    Jet Ω D n ((a:ℂ) • f) (a*K) := by
  simpa only [Complex.norm_real,Real.norm_of_nonneg ha] using p.scale (a:ℂ)

theorem Jet.neg (p : Jet Ω D n f K) : Jet Ω D n (-f) K := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using p.scale (-1:ℂ)

theorem Jet.sub (p : Jet Ω D n f K) (q : Jet Ω D n g L) : Jet Ω D n (f-g) (K+L) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem Jet.conj (p : Jet Ω D n f K) : Jet Ω D n (Normal.conjugate f) K := by
  have aux {n : ℕ} {a : Coef X} (r : Jet Ω D n a K) : sizeOn Ω (Normal.conjugate a) K := by
    intro y hy
    change ‖starRingEnd ℂ (a.val y)‖ ≤ _
    rw [Complex.norm_conj]
    exact r.size y hy
  induction n generalizing f with
  | zero => exact of_zero p.pos (aux p)
  | succ n ih =>
    refine of_succ p.pos (aux p) ?_
    intro y hy
    rw [show dc y (Normal.conjugate f) = Normal.conjugate (dc y f) from
      Subtype.ext (funext (fun x => dc_conjugate y x f))]
    exact ih (p.deriv hy)

theorem dc_product (y : X) (a b : Coef X) :
    dc y (a*b) = dc y a * b + a * dc y b :=
  Subtype.ext (partial_mul (coeff_smooth a) (coeff_smooth b) y)

theorem Jet.mul (p : Jet Ω D n f K) (q : Jet Ω D n g L) : Jet Ω D n (f*g) (2^n*K*L) := by
  have hp := p.pos
  have hq := q.pos
  have aux {n : ℕ} {a b : Coef X} (p : Jet Ω D n a K) (q : Jet Ω D n b L) :
      sizeOn Ω (a*b) (2^n*K*L) := by
    intro x hx
    change ‖a.val x * b.val x‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((p.size x hx).trans (le_mul_of_one_le_left hp
      (one_le_pow₀ (by norm_num)))) (q.size x hx) (norm_nonneg _) (by positivity)
  induction n generalizing f g with
  | zero => exact of_zero (by positivity) (aux p q)
  | succ n ih =>
    refine of_succ (by positivity) (aux p q) ?_
    intro y hy
    rw [dc_product]
    exact ((ih (p.deriv hy) (q.lower (Nat.le_succ _))).add
      (ih (p.lower (Nat.le_succ _)) (q.deriv hy))).mono (by rw [pow_succ]; exact le_of_eq (by ring))

theorem Jet.sum [Fintype ι] {f : ι → Coef X} {C : ι → ℝ}
    (hf : ∀ i, Jet Ω D n (f i) (C i)) : Jet Ω D n (∑ i, f i) (∑ i, C i) := by
  classical
  suffices ∀ t : Finset ι, Jet Ω D n (∑ i ∈ t, f i) (∑ i ∈ t, C i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero Ω D n
  | @insert i t ht ih => rw [Finset.sum_insert ht,Finset.sum_insert ht]; exact (hf i).add ih

theorem Jet.iter (p : Jet Ω D n f K) (hx : x ∈ D) (hm : m ≤ n) :
    sizeOn Ω ((dc x ^ m) f) K := by
  induction m generalizing n f with
  | zero => rw [pow_zero,Module.End.one_apply]; exact p.size
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih ((p.lower hm).deriv hx) le_rfl

theorem Jet.coeff (p : Jet Ω D n f K) (ht : tang s ⊆ D) (hn : 3 ≤ n) :
    AxialBlock.Coeff s Ω f K := by
  have one : 1 ≤ n := by omega
  have b := p.lower one
  exact ⟨fun j hj => p.iter (ht (tangT s)) (hj.trans hn),
    (b.deriv (ht (tangS s))).size,(b.deriv (ht (tangY s))).size,
    fun i => (b.deriv (ht (tangU s i))).size,fun i => (b.deriv (ht (tangZ s i))).size⟩

end
end OnePatch.Physical.Geometry

