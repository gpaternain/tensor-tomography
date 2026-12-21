import OrderedScale
import ScaleWeightOperators

/-! Nonvacuity of the ordered parameter estimates. Match the Fourier
weight to the chosen rational regularizer D = 16 in §3. -/
namespace OnePatch.Angular.Calculus.Setting
open Filter
noncomputable section
set_option maxHeartbeats 1600000

variable {Ψ : ℝ → Type*}

/-- Arbitrarily small admissible radii suffice for the ordered filter. -/
theorem tail_neBot (h : ∀ r : ℝ, 0 < r → ∃ ε, 0 < ε ∧ ε < r ∧ Nonempty (Ψ ε)) :
    (tail Ψ).NeBot := by
  rw [← frequently_true_iff_neBot]
  intro he
  obtain ⟨r,hr,hp⟩ := uniform he
  obtain ⟨ε,hε,hεr,⟨ψ⟩⟩ := h r hr
  obtain ⟨a,ha,h₁⟩ := hp ε hε hεr ψ
  exact h₁ a le_rfl 1 le_rfl ha trivial

def mode {E X : Type*} (w : Setting Ψ) (τ : ℝ) (ht : |τ| ≤ 1/4) (η : E) (ξ : X) :
    Mode E X where
  N := w.N
  s := w.A * w.N
  κ := ((16:ℝ)^2 - 1) * (w.A * w.N)^2
  time := τ
  η := η
  ξ := ξ
  count := w.count
  large := mul_le_mul_of_nonneg_right w.large (by positivity)
  gap := mul_nonneg (by norm_num) (sq_nonneg _)
  window := ht

variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]

omit [NormedAddCommGroup X] in
theorem T_eq (w : Setting Ψ) {τ : ℝ} (ht : |τ| ≤ 1/4) (η : E) (ξ : X) :
    (w.mode τ ht η ξ).T = (16 * (w.A*w.N))^2 + Real.exp (τ^2) * ‖η‖^2 := by
  simp only [Mode.T,Mode.B,mode,slopeB]
  ring

theorem ratio_small :
    ∀ᶠ w in tail Ψ, ∀ τ (ht : |τ| ≤ 1/4) (η : E) (ξ : X) (b j t : ℤ),
      let p := w.mode τ ht η ξ
      p.weight (b+1) (j-1) t ≤ w.radius * p.weight b j t := by
  filter_upwards [absorb_cutoff (Ψ := Ψ) (fun _ _ => 9)] with w hw
  intro τ ht η ξ b j t p
  have hp : 0 < w.A := lt_of_lt_of_le (by norm_num) w.large
  have hn : 0 < (w.N : ℝ) := by exact_mod_cast (show 0 < w.N from w.count)
  have eq : 9 * p.N / p.s = 9 / w.A := by
    change 9 * w.N / (w.A * w.N) = 9 / w.A
    field_simp
    ring
  exact (p.ratio_small b j t).trans
    (mul_le_mul_of_nonneg_right (eq.trans_le hw) (p.weight_pos ..).le)

end
end OnePatch.Angular.Calculus.Setting
