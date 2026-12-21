import Residual
import CRBoundary
import Combined

/-! Identify windows from real and complex integral bounds and
connect the transport upper bound with the existing coercivity theorem. -/
namespace OnePatch.Link
open Set Metric Real Filter MeasureTheory Residual Cutoff Curvature
noncomputable section
variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E} {Q W : Op E}
  {χ : R} {T : Diff M} {v k : E} {h r d B K C C₀ m L lam A N : ℝ} {n : ℕ}

section Windows
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [SecondCountableTopologyEither X H] (μ : Measure X) [IsFiniteMeasure μ]

/-- Supply a radial window from pointwise differentiation on the
coordinate box and integral estimates of the zeroth translate. -/
def of_integrals (F : ℕ → ℂ → C(X,H)) {U : Set ℂ} (hu : IsOpen U)
    (hr : closedBall 0 r ⊆ U) (hr' : 0 < r) (hh : 0 < h) (hb : 0 ≤ B)
    (hd : ∀ i ≤ n, ∀ z ∈ U, ∀ x, HasDerivAt (fun t => F i t x) (F (i+1) z x) z)
    (hg : ∀ i ≤ n, ContinuousOn (fun p : ℂ × X => F (i+1) p.1 p.2) (U ×ˢ univ))
    (diam : ∀ z ∈ closedBall (0:ℂ) r, z.im = 0 → (∫ x, ‖F 0 z x‖^2 ∂μ) ≤ B^2)
    (big : ∀ z ∈ closedBall (0:ℂ) r, (∫ x, ‖F 0 z x‖^2 ∂μ) ≤ (B * exp (d/h))^2)
    (eqn : ∀ i ≤ n, ‖Q ((D T h ^ i) v)‖ ^ 2 = (h^i)^2 * (∫ x, ‖F i 0 x‖^2 ∂μ)) :
    Window (Lp H 2 μ) Q T v n h r d B where
  f := Translate.family μ (F 0)
  hol := (Translate.differentiableOn μ hu (hd 0 (Nat.zero_le _)) (hg 0 (Nat.zero_le _))).mono hr
  real_bound z hz hi := (Translate.norm_le μ (F 0) z hb).mpr (diam z hz hi)
  complex_bound z hz := (Translate.norm_le μ (F 0) z (by positivity)).mpr (big z hz)
  identification := by
    intro i hi
    rw [Translate.jet μ (F := F) hu (hr (mem_closedBall_self hr'.le))
      (fun l hl => hd l (hl.le.trans hi)) (fun l hl => hg l (hl.le.trans hi))]
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [eqn i hi, mul_pow, Translate.norm_sq]

end Windows

variable {H J ι : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [Fintype ι] [DecidableEq ι]
    (s : Spray ι M) {c δ q : ℝ}

/-- A large selected cell with the specified norm identification cannot
satisfy both the translation hypotheses and the coercive cell data.
There is no small-residual assumption. -/
theorem exclude (w : Windows s H Q (W k) h r d (m * exp (-5*lam*L)))
    (hh : 0 < h) (hs : h ≤ r) (ht : h ≤ 1) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : s.Supports Q χ K) (pc : s.Weight Q W h C) (hc : s.Coeff W C₀)
    (hw : M χ (s.operator h k) = 0)
    (hN : 0 < N) (hlo : m * exp (-lam*L) ≤ N) (hlam : 0 < lam)
    (cell : Combined.Cell J ι c δ q)
    (heq : ‖cell.P cell.w‖ = ‖W (s.operator h (M χ k))‖ / N)
    (hstep : cell.h = h) (hscale : cell.A / cell.h = L)
    (hL : max (Combined.threshold (Fintype.card ι) c δ q)
      (5 * (factor ι C₀ K C r d)^2) < L) : False := by
  have hp := normalized s w hh hs ht hd hm hk pc hc hw hN hlo
  have hL' := (le_max_right _ _).trans_lt hL
  have hpos : 0 < L := lt_of_le_of_lt (by positivity) hL'
  apply cell.no_small_residual (factor ι C₀ K C r d) (by rw [hscale]; exact hL)
  rw [heq,hstep,mul_comm]
  apply hp.trans
  have h₁ := hc.pos
  have h₂ := hk.pos
  apply mul_le_of_le_one_right
  · unfold factor jetFactor Spray.constant
    positivity
  · rw [exp_le_one_iff]
    nlinarith [mul_pos hlam hpos]

end
end OnePatch.Link
