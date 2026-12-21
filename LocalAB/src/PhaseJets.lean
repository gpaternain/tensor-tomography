import PhaseLocal

/-! Local reciprocal jets by induction on the derivative order. All
directions in this argument may include the imaginary slope directions. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

variable {D : Set X} {n : ℕ} {K M σ : ℝ}

def invCap (M : ℝ) : ℕ → ℝ
  | 0 => 2
  | n+1 => 2 + 2^n * (2^n * invCap M n * invCap M n) * M

theorem invCap_two (hM : 0 ≤ M) (n : ℕ) : 2 ≤ invCap M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [invCap]
    have hp : 0 ≤ invCap M n := by linarith
    exact le_add_of_nonneg_right (by positivity)

theorem Jet.squareCap (hf : Jet Ω D n f K) : Jet Ω D n (f^2) (2^n*K*K) := by
  rw [pow_two]
  exact hf.mul hf

theorem Reciprocal.jets (hv : Reciprocal Ω f v) (ho : IsOpen Ω)
    (hf : Jet Ω D n f M) (h : ∀ x ∈ Ω, 1/2 ≤ ‖f.val x‖) :
    Jet Ω D n v (invCap M n) := by
  have hs : sizeOn Ω v 2 := fun x hx => hv.lower hx (h x hx)
  have hp := hf.pos
  induction n with
  | zero => exact Jet.of_zero (by norm_num : (0:ℝ) ≤ 2) hs
  | succ n ih =>
    have h₁ := invCap_two hp (n+1)
    refine Jet.of_succ (le_trans (by norm_num : (0:ℝ) ≤ 2) h₁) (fun x hx => (hs x hx).trans h₁) ?_
    intro t ht
    have hr := ih (hf.lower (Nat.le_succ n))
    have ha := (hr.squareCap.mul (hf.deriv ht)).neg
    refine (ha.congr ho (hv.deriv ho t).symm).mono ?_
    rw [invCap]
    exact le_add_of_nonneg_left (by norm_num)

def sqCost (n : ℕ) (M : ℝ) := 2^n*M*M

def sqDiffCost (n : ℕ) (M K : ℝ) := 2^n*K*(M+M)

theorem Jet.sq_diff (hf : Jet Ω D n f M) (hg : Jet Ω D n g M)
    (he : Jet Ω D n (f-g) (K*σ)) :
    Jet Ω D n (f^2-g^2) (sqDiffCost n M K * σ) := by
  have h := he.mul (hf.add hg)
  rw [show (f-g)*(f+g) = f^2-g^2 by ring] at h
  exact h.mono (by unfold sqDiffCost; exact le_of_eq (by ring))

theorem Jet.realpart (hf : Jet Ω D n f K) (ho : IsOpen Ω)
    (he : ∀ x ∈ Ω, g.val x = (f.val x).re) : Jet Ω D n g K := by
  have hp := (hf.add hf.conj).realScale (1/2) (by norm_num)
  apply (hp.mono (show 1/2*(K+K) ≤ K by linarith)).congr ho
  intro x hx
  change ((1/2:ℝ):ℂ)*(f.val x + conj (f.val x)) = g.val x
  rw [he x hx, Complex.add_conj]
  push_cast
  ring

theorem Jet.sum_const [Fintype ι] {p : ι → Coef X}
    (hp : ∀ i, Jet Ω D n (p i) K) :
    Jet Ω D n (∑ i, p i) (Fintype.card ι * K) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Jet.sum (C := fun _ => K) hp

end
end OnePatch.Physical.Geometry
