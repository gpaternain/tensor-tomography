import Jets
import Core
import Translate

/-!
From holomorphic translations to the normalized transport residual.
Both the real and coarse complex bounds are for undifferentiated
radial translates. The target space H may be the ambient L² space
although the operator domain E is incomplete.
-/
namespace OnePatch.Residual
open Cutoff Curvature Metric Set Real
noncomputable section
variable {H E R ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing R] [Algebra ℂ R]
  {M : R →ₐ[ℂ] Module.End ℂ E} {Q W : Op E} {T : Diff M} {χ : R}
  {v k : E} {h r d B K C C₀ m L lam A N : ℝ} {n : ℕ}

/-- A translation on a fixed complex disc. The last field identifies
derivatives, without assuming estimates on them. -/
structure Window (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : Op E) (T : Diff M) (v : E) (n : ℕ) (h r d B : ℝ) where
  f : ℂ → H
  hol : DifferentiableOn ℂ f (closedBall 0 r)
  real_bound : ∀ z ∈ closedBall (0:ℂ) r, z.im = 0 → ‖f z‖ ≤ B
  complex_bound : ∀ z ∈ closedBall (0:ℂ) r, ‖f z‖ ≤ B*exp (d/h)
  identification : ∀ i ≤ n, ‖Q ((D T h ^ i) v)‖ = h^i * ‖iteratedDeriv i f 0‖

def jetFactor (r d : ℝ) := 64 * exp (3*d/r)

theorem controls (w : Window H Q T v n h r d B) (hh : 0 < h) (hs : h ≤ r)
    (hd : 0 ≤ d) (hb : 0 ≤ B) (hn : n ≤ 3) :
    Control Q T h v n (jetFactor r d * B) := by
  intro i hi
  rw [w.identification i hi]
  have hr := hh.trans_le hs
  apply (Strip.scaled_jet i hr hh hs hd hb w.hol w.real_bound w.complex_bound).trans
  have hj : i*(i+1)/2 ≤ 6 := by
    have he : i * (i+1) ≤ 3 * (3+1) := Nat.mul_le_mul (hi.trans hn) (Nat.succ_le_succ (hi.trans hn))
    omega
  have hp : (2:ℝ)^(i*(i+1)/2) ≤ 64 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ B * exp (3*d/r))).trans_eq
    (by unfold jetFactor; ring)

variable [Fintype ι] (s : Spray ι M)

/-- The three radial families needed after conjugation. -/
structure Windows (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (Q : Op E) (v : E) (h r d B : ℝ) where
  raw : Window H Q s.T v 3 h r d B
  Y : Window H Q s.T (D s.Y h v) 1 h r d B
  U : ∀ i, Window H Q s.T (D (s.U i) h v) 2 h r d B

omit [Fintype ι] in
theorem local_bounds (w : Windows s H Q v h r d B)
    (hh : 0 < h) (hs : h ≤ r) (hd : 0 ≤ d) (hb : 0 ≤ B) :
    s.Local Q v h (jetFactor r d * B) :=
  ⟨by unfold jetFactor; positivity, controls w.raw hh hs hd hb le_rfl,
    controls w.Y hh hs hd hb (by decide), fun i => controls (w.U i) hh hs hd hb (by decide)⟩

def factor (ι : Type*) [Fintype ι] (C₀ K C r d : ℝ) :=
  Spray.constant ι C₀ * (K * ((1+8*C)^4 * jetFactor r d))

theorem bound (w : Windows s H Q (W k) h r d B)
    (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hb : 0 ≤ B)
    (hk : s.Supports Q χ K) (pc : s.Weight Q W h C) (hc : s.Coeff W C₀)
    (hw : M χ (s.operator h k) = 0) :
    ‖W (s.operator h (M χ k))‖ ≤ h * factor ι C₀ K C r d * B := by
  exact (s.local_residual hk pc (local_bounds s w hh hs hd hb) hh.le ht hc hw).trans_eq
    (by unfold factor; simp only [mul_assoc])

theorem normalized (w : Windows s H Q (W k) h r d (m * exp (-5*lam*L)))
    (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : s.Supports Q χ K) (pc : s.Weight Q W h C) (hc : s.Coeff W C₀)
    (hw : M χ (s.operator h k) = 0)
    (hN : 0 < N) (hlo : m * exp (-lam*L) ≤ N) :
    ‖W (s.operator h (M χ k))‖ / N ≤ h * factor ι C₀ K C r d * exp (-4*lam*L) := by
  have hi := bound s w hh hs ht hd (by positivity) hk pc hc hw
  apply Collars.normalize_error hN hlo
  · have hp := hc.pos
    have hq := hk.pos
    unfold factor jetFactor Spray.constant
    positivity
  · rw [mul_assoc (h * factor ι C₀ K C r d)]
    exact hi

end
end OnePatch.Residual
