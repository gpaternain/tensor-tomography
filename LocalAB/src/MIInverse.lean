import MIObservation

/-! The physical implication of the retained inverse approximation on a fixed patch. -/
namespace OnePatch.Midpoint
open MeasureTheory Metric Filter OnePatch.Angular.Calculus.Realization
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  [Measure.IsAddHaarMeasure (volume : Measure (ℝ × E))]
  {p : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {Ψ : ℝ → Type*} {e : (Fin p → ℝ) → E}
    {L : Lp ℂ 2 (volume : Measure (ℝ × E)) →L[ℂ] H}

open OnePatch.Angular.Calculus
variable [CompleteSpace H]

/-- The error is measured in the actual observed function on an open slope ball.
The base observation and the open ball are fixed before the asymptotic parameter. -/
theorem inverse_germ (hc : Continuous e) (he : ∀ η, ‖η‖ ≤ ‖e η‖) (u : Test E)
    {d τ A r B : ℝ} (hd : 0 < d) (ht : 0 < τ) (hr : 0 < r) (hb : 0 ≤ B)
    (h : ∀ᶠ n : ℕ in atTop, ∃ w : Setting Ψ, w.N = n ∧ w.A = A ∧
      (∫ x in ball 0 r, ‖observed e L (u - inverseApprox w d u) x‖^2) ≤
        B * Real.exp (-2*τ*n)) :
    HolomorphicTrace (observed e L u) := by
  obtain ⟨M,hm,hm',hM⟩ := spectrum_control (L := L) he u
  have hu (η) : ‖spectrum e L u η‖ ≤ M η := by
    simpa only [one_mul] using hM u η 1 zero_le_one (fun _ => by simp)
  apply analytic_of_profiles (tailRadius_pos A d τ) ht hr hb (spectrum_int hc he u) hu hm hm'
  filter_upwards [h] with n hn
  obtain ⟨w,hw,hA,hb'⟩ := hn
  let v := inverseApprox w d u
  refine ⟨spectrum e L v,spectrum_int hc he v,?_,?_,?_,?_⟩
  · intro η
    have hh := hM v η 1 zero_le_one (fun y => by
      rw [one_mul]
      exact rep_inverseApprox_le w d u _)
    rwa [one_mul] at hh
  · intro η hη
    apply hM v η _ (by positivity)
    intro y
    rw [← hw]
    exact rep_inverseApprox_high w hd ht.le u _ (by rw [hA,hw]; exact hη.le.trans (he η))
  · have hi := ((observed_continuous (L := L) hc he v).sub
      (observed_continuous (L := L) hc he u)).norm.pow 2
    exact (hi.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  · have hsub (x : Fin p → ℝ) :
        ‖trace (spectrum e L v) x - trace (spectrum e L u) x‖ =
          ‖observed e L (u - inverseApprox w d u) x‖ := by
      rw [observed_sub hc he,norm_sub_rev]
      rfl
    simp_rw [hsub]
    exact hb'

end
end OnePatch.Midpoint
