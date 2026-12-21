import RPatch
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open scoped FourierTransform
open OnePatch.Packets MeasureTheory.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

variable {Ψ : ℝ → Type*}

open Module Real

theorem PhysicalMatch.exact_norm {V : ℝ × E → E → ℂ} {v : Test E} (h : PhysicalMatch V v) :
    ‖v‖ ^ 2 = jac (finrank ℝ E) *
      ∫ z : (ℝ × E) × E, ‖V z.1 z.2‖^2 ∂volume.prod volume := by
  rw [← h.toMatches.full_eq h.spectral,integral_prod _ h.physical,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  exact analysis_sq (h.contSlope y) (h.intSlope y) (h.intFourier y)

theorem PhysicalMatch.compare {V W : ℝ × E → E → ℂ} {v u : Test E}
    (h : PhysicalMatch V v) (k : PhysicalMatch W u) {c : ℝ} (hc : 0 ≤ c)
    (hvw : ∀ y q, ‖V y q‖ ≤ c * ‖W y q‖) : ‖v‖ ≤ c * ‖u‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [h.exact_norm,mul_pow,k.exact_norm,mul_left_comm (c^2)]
  apply mul_le_mul_of_nonneg_left _ (jac_pos _).le
  rw [← integral_const_mul]
  refine integral_mono h.physical (k.physical.const_mul _) ?_
  intro z
  exact (pow_le_pow_left₀ (norm_nonneg _) (hvw z.1 z.2) 2).trans_eq (mul_pow ..)

structure SplitProfile (U : (Family E Ψ)ˣ) (w : Setting Ψ) (u v : Test E)
    (p : ℝ × E → E → ℝ) (r : ℝ) where
  f : ℝ × E → E → ℂ
  cut : ℝ × E → E → ℝ
  bounds : ∀ y q, cut y q ∈ Set.Icc (0:ℝ) 1
  support : ∀ y q, cut y q ≠ 0 → -r ≤ p y q
  raw : PhysicalMatch f (action w (filterOp E Ψ) u)
  shifted : PhysicalMatch (fun y => attenuate (p y) w.N (f y)) (weighted U w u)
  far : PhysicalMatch (fun y q => ((1-cut y q : ℝ) : ℂ) * f y q) v
  near : PhysicalMatch (fun y q => ((cut y q : ℝ) : ℂ) * f y q)
    (action w (filterOp E Ψ) u - v)

variable {U : (Family E Ψ)ˣ} {w : Setting Ψ} {u v : Test E} {p : ℝ × E → E → ℝ} {r : ℝ}

theorem SplitProfile.contract (h : SplitProfile U w u v p r) :
    ‖v‖ ≤ ‖action w (filterOp E Ψ) u‖ := by
  simpa only [one_mul] using h.far.compare h.raw zero_le_one (by
    intro y q
    obtain ⟨h₁,h₂⟩ := h.bounds y q
    rw [norm_mul,Complex.norm_of_nonneg (sub_nonneg.mpr h₂)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ h₁) (norm_nonneg _))

theorem SplitProfile.near_le (h : SplitProfile U w u v p r) :
    ‖action w (filterOp E Ψ) u - v‖ ≤ exp (r*w.N) * ‖weighted U w u‖ := by
  apply h.near.compare h.shifted (exp_pos _).le
  intro y q
  obtain ⟨h₁,h₂⟩ := h.bounds y q
  rw [norm_mul,Complex.norm_of_nonneg h₁,attenuate,norm_mul,Complex.norm_of_nonneg
    (exp_pos _).le,← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hz : h.cut y q = 0
  · exact hz.trans_le (exp_pos _).le
  · exact h₂.trans (Real.one_le_exp_iff.mpr (by
      nlinarith [mul_le_mul_of_nonneg_left (h.support y q hz) (Nat.cast_nonneg (α := ℝ) w.N)]))

end
end OnePatch.Angular.Calculus.Realization
