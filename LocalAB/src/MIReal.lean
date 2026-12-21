import FTube

/-! Quantitative passage from local squared error to uniform error. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Real
noncomputable section
set_option maxHeartbeats 1400000

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] {μ : Measure X} [μ.IsAddHaarMeasure]

theorem small_ball_lower {r δ L : ℝ} {f : X → H} {x : X}
    (hx : x ∈ ball (0 : X) (r/2)) (hd : 0 < δ) (hdr : δ ≤ r/2) (hl : 0 ≤ L)
    (hlip : ∀ y z, ‖f y - f z‖ ≤ L * ‖y-z‖)
    (hi : IntegrableOn (fun y => ‖f y‖^2) (ball 0 r) μ) :
    (δ ^ Module.finrank ℝ X * μ.real (ball 0 1)) * (max (‖f x‖ - L*δ) 0)^2 ≤
      ∫ y in ball 0 r, ‖f y‖^2 ∂μ := by
  haveI := FiniteDimensional.proper ℝ X
  have sub : ball x δ ⊆ ball (0 : X) r := by
    intro y hy
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x 0]
  have vol : μ.real (ball x δ) = δ ^ Module.finrank ℝ X * μ.real (ball 0 1) := by
    rw [Measure.real_def, Measure.addHaar_ball_of_pos μ x hd,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [← vol, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrableOn_const.mpr (.inr measure_ball_lt_top))
    (hi.mono_set sub) measurableSet_ball ?_) (setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun y => sq_nonneg _) (Filter.Eventually.of_forall sub))
  intro y hy
  apply (sq_le_sq₀ (le_max_right _ _) (norm_nonneg _)).mpr
  have hy' : ‖x-y‖ ≤ δ := by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hy).le
  exact max_le (by linarith [norm_sub_norm_le (f x) (f y), hlip x y,
    mul_le_mul_of_nonneg_left hy' hl]) (norm_nonneg _)

theorem real_interpolation (μ : Measure X) [μ.IsAddHaarMeasure] (H : Type*)
    [NormedAddCommGroup H] {r τ L B : ℝ} (hr : 0 < r) (ht : 0 < τ)
    (hl : 0 ≤ L) (hb : 0 ≤ B) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ σ ≤ τ ∧ ∀ (n : ℝ), 0 ≤ n → ∀ f : X → H,
      (∀ y z, ‖f y - f z‖ ≤ L * ‖y-z‖) →
      IntegrableOn (fun y => ‖f y‖^2) (ball 0 r) μ →
      (∫ y in ball 0 r, ‖f y‖^2 ∂μ) ≤ B * exp (-2*τ*n) →
      ∀ x ∈ ball 0 (r/2), ‖f x‖ ≤ C * exp (-σ*n) := by
  haveI := FiniteDimensional.proper ℝ X
  let m := Module.finrank ℝ X
  let σ := 2*τ / ((m:ℝ)+2)
  have hs : 0 < σ := by unfold σ; positivity
  have he : σ*((m:ℝ)+2) = 2*τ := div_mul_cancel₀ _ (by positivity)
  have hV : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  let V := (r/2)^m * μ.real (ball 0 1)
  have hv : 0 < V := by unfold V; positivity
  let D := √(B/V)
  have hd : 0 ≤ D := Real.sqrt_nonneg _
  refine ⟨D + L*(r/2)+1,σ,by positivity,hs,?_,?_⟩
  · nlinarith [mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) m)]
  intro n hn f hli hi h x hx
  let s := exp (-σ*n)
  have hsp : 0 < s := exp_pos _
  have hsl : s ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hex : exp (-2*τ*n) = s^m * s^2 := by
    unfold s
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    push_cast
    congr 1
    linarith [congrArg (fun v : ℝ => v*n) he]
  have low := (small_ball_lower hx (show 0 < r/2*s by positivity)
    (mul_le_of_le_one_right (by positivity) hsl) hl hli hi).trans h
  let a := max (‖f x‖ - L*(r/2*s)) 0
  have ha : a ≤ D*s := by
    apply (sq_le_sq₀ (le_max_right _ _) (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show 0 < (r/2*s)^m * μ.real (ball 0 1) by positivity)
    refine low.trans ?_
    have hvd : V*D^2 = B := by
      rw [show D^2 = B/V from Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hv.ne']
    rw [hex, mul_pow (r/2) s]
    exact le_of_eq (by
      unfold V at hvd
      linear_combination -(s^m*s^2) * hvd)
  have hle : ‖f x‖ - L*(r/2*s) ≤ D*s := (le_max_left _ _).trans ha
  change ‖f x‖ ≤ _ * s
  linarith

end
end OnePatch.Midpoint
