import RPowerSpectral

/-! Pass directly from coercivity to estimates on every inverse power.
The pre-existing algebraic inverse avoids completeness assumptions. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
variable {Ψ : ℝ → Type*}


theorem resolvent_conjugate (w : Setting Ψ) (U : (Family E Ψ)ˣ)
    (h : ∀ v, s w ^ 2 * ‖v‖^2 / 2 ≤ ⟪action w (conjugate U (baseB E Ψ)) v,v⟫)
    (v : Test E) :
    ‖action w (conjugate U (Binv E Ψ)) v‖ ≤ (2 / s w ^ 2) * ‖v‖ := by
  let y := action w (conjugate U (Binv E Ψ)) v
  have hx : action w (conjugate U (baseB E Ψ)) y = v := by
    change action w (conjugate U (baseB E Ψ) * conjugate U (Binv E Ψ)) v = v
    rw [← map_mul,B_inverse.1,map_one,map_one]
    rfl
  have hy := h y
  rw [hx] at hy
  have hu := hy.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have hs := zero_lt_one.trans_le (s_one w)
  change ‖y‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg y) with he|hp
  · rw [← he]
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hu]

theorem resolvent_shifted_power (w : Setting Ψ) (U : (Family E Ψ)ˣ)
    (h : ∀ v, s w ^ 2 * ‖v‖^2 / 2 ≤ ⟪action w (conjugate U (baseB E Ψ)) v,v⟫)
    (l : ℕ) (v : Test E) :
    ‖action w (↑U : Family E Ψ) (action w (Binv E Ψ ^ l) v)‖ ≤
      (2 / s w ^ 2)^l * ‖action w (↑U : Family E Ψ) v‖ := by
  change ‖action w ((↑U : Family E Ψ) * Binv E Ψ ^ l) v‖ ≤ _
  rw [← push U (Binv E Ψ ^ l), map_pow]
  exact action_power_le w (conjugate U (Binv E Ψ)) (by positivity : 0 ≤ 2 / s w ^ 2)
    (resolvent_conjugate w U h) l (action w (↑U : Family E Ψ) v)

theorem resolvent_local (w : Setting Ψ) (U : (Family E Ψ)ˣ)
    (h : ∀ v, s w ^ 2 * ‖v‖^2 / 2 ≤ ⟪action w (conjugate U (baseB E Ψ)) v,v⟫)
    (a : ℝ) (R : Test E → ℝ)
    (hr : ∀ u, Real.exp (a * s w) * R u ≤ ‖action w (↑U : Family E Ψ) u‖)
    (l : ℕ) (v : Test E) (hv : action w (↑U : Family E Ψ) v = v) :
    R (action w (Binv E Ψ ^ l) v) ≤ Real.exp (-a * s w) * (2 / s w ^ 2)^l * ‖v‖ := by
  have he := (hr _).trans (resolvent_shifted_power w U h l v)
  rw [hv] at he
  rw [neg_mul,Real.exp_neg,mul_assoc,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact he

end
end OnePatch.Angular.Calculus.Realization
