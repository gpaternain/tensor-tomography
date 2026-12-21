import MLLine
import JRapid

/-! Transfer all base Fourier decay to a single complex slope ball. -/
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def RapidBall (G : X → (Fin p → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ξ, ∀ z ∈ ball 0 r,
    (1 + ‖ξ‖)^k * ‖G ξ z‖ ≤ C

private theorem interpolate_power {g : (Fin p → ℂ) → ℂ} {R C w : ℝ}
    (hR : 0 < R) (hC : 0 < C) (hw : 1 ≤ w)
    (hd : DifferentiableOn ℂ g (ball 0 R))
    (hb : ∀ z ∈ ball 0 R, ‖g z‖ ≤ C)
    (hr : ∀ x ∈ ball 0 R, w^2 * ‖g (realAngles x)‖ ≤ C) :
    ∀ z ∈ ball 0 (R/8), w * ‖g z‖ ≤ C := by
  have hw' : 0 < w := by linarith
  have hb' : C/w^2 * exp (2*log w) = C := by
    rw [two_mul,exp_add,exp_log hw',← sq,div_mul_cancel₀ _ (by positivity)]
  intro z hz
  have h := propagate_ball (δ := 1/4) (M := C/w^2) (B := 2*log w) hR
    (by positivity) (mul_nonneg (by norm_num) (log_nonneg hw))
    (by norm_num) (by norm_num) hd
    (fun y hy => (hb y hy).trans_eq hb'.symm)
    (fun x hx => (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hr x hx))
    (z := z) (by rw [show R*(1/4)/2 = R/8 by ring]; exact hz)
  rw [show 2 * log w * (2*(1/4)) = log w by ring,exp_log hw'] at h
  exact (mul_le_mul_of_nonneg_left h hw'.le).trans_eq (by field_simp; ring)

theorem transfer_decay {G : X → (Fin p → ℂ) → ℂ} {R M : ℝ}
    (hR : 0 < R) (hd : ∀ ξ, DifferentiableOn ℂ (G ξ) (ball 0 R))
    (hb : ∀ ξ, ∀ z ∈ ball 0 R, ‖G ξ z‖ ≤ M)
    {f : X × (Fin p → ℝ) → ℂ} (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : ∀ ξ, ∀ x ∈ ball (0 : Fin p → ℝ) R,
      G ξ (realAngles x) = 𝓕 (fun y => f (y,x)) ξ) :
    RapidBall G (R/8) := by
  intro k
  obtain ⟨C,hC,h⟩ := uniform_fourier_decay f hs hc (k*2)
  refine ⟨max C M,lt_max_of_lt_left hC,fun ξ => ?_⟩
  apply interpolate_power hR (lt_max_of_lt_left hC)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ξ))) (hd ξ)
    (fun z hz => (hb ξ z hz).trans (le_max_right _ _))
  intro x hx
  rw [he ξ x hx,← pow_mul]
  exact (h x ξ).trans (le_max_left _ _)

end
end OnePatch.Midpoint
