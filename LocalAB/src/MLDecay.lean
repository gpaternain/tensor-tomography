import MLLine

/-! Exponentially accurate holomorphic approximants have geometrically decaying
successive differences on a fixed smaller complex ball. -/
namespace OnePatch.Midpoint
open OnePatch.Physical.Geometry.Contour
open Filter Set Metric
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

variable {p : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

omit [NormedSpace ℂ H] in
private theorem pair_growth {x y v : H} {C b t : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (ht : t ≤ b)
    (hx : ‖x - v‖ ≤ C * Real.exp (t * n))
    (hy : ‖y - v‖ ≤ C * Real.exp (t * (n+1:ℕ))) :
    ‖y - x‖ ≤ (C * (Real.exp b + 1)) * Real.exp (t * n) := by
  have hb := Real.exp_le_exp.mpr ht
  calc
    _ = ‖(y-v) - (x-v)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ C * Real.exp (t * (n+1:ℕ)) + C * Real.exp (t * n) :=
      (norm_sub_le _ _).trans (add_le_add hy hx)
    _ = (C * (Real.exp t + 1)) * Real.exp (t * n) := by
      rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
      ring
    _ ≤ _ := by gcongr

/-- A common region and summable majorant for all sufficiently late differences. -/
theorem normal_differences {F : ℕ → (Fin p → ℂ) → H} {u : (Fin p → ℝ) → H}
    {R C a b : ℝ} (hR : 0 < R) (hC : 0 < C) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ∀ᶠ N in atTop, DifferentiableOn ℂ (F N) (ball 0 R) ∧
      (∀ z ∈ ball 0 R, ‖F N z‖ ≤ C * Real.exp (b * N)) ∧
      (∀ x ∈ ball 0 R, ‖F N (realAngles x) - u x‖ ≤ C * Real.exp (-a * N))) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ᶠ N in atTop, ∀ z ∈ ball 0 r,
      ‖F (N+1) z - F N z‖ ≤ (C * (Real.exp b + 1)) * Real.exp (-(a/2) * N) := by
  let δ := a / (4 * (a+b))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := (div_le_iff₀ (by positivity : 0 < 4 * (a+b))).mpr (by linarith)
  have he : (a+b)*(2*δ) = a/2 := by
    have ht : 0 < a+b := by positivity
    unfold δ
    field_simp
    ring
  refine ⟨R*δ/2,by positivity,by nlinarith,?_⟩
  filter_upwards [hf, (tendsto_add_atTop_nat 1).eventually hf] with N h h'
  intro z hz
  let M := (C * (Real.exp b + 1)) * Real.exp (-a * N)
  let B := (a+b) * N
  let g := fun z => F (N+1) z - F N z
  have hg : ∀ z ∈ ball 0 R, ‖g z‖ ≤ M * Real.exp B := by
    intro w hw
    have hx : ‖F N w - 0‖ ≤ C * Real.exp (b * N) := by simpa using h.2.1 w hw
    have hy : ‖F (N+1) w - 0‖ ≤ C * Real.exp (b * (N+1:ℕ)) := by
      simpa using h'.2.1 w hw
    refine (pair_growth hC.le le_rfl hx hy).trans_eq ?_
    unfold M B
    rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
    congr 2
    ring
  have hr : ∀ x ∈ ball 0 R, ‖g (realAngles x)‖ ≤ M := fun x hx =>
    pair_growth hC.le (by linarith : -a ≤ b) (h.2.2 x hx) (h'.2.2 x hx)
  have hg' : DifferentiableOn ℂ g (ball 0 R) := h'.1.sub h.1
  refine (propagate_ball hR (by unfold M; positivity) (by unfold B; positivity)
    hδ hδ' hg' hg hr hz).trans_eq ?_
  unfold M B
  rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  congr 2
  rw [mul_right_comm (a+b) _ _,he]
  ring

end
end OnePatch.Midpoint
