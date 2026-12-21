import MSSymbol

/-! Pointwise bounds for the retained inverse on the full phase space. -/

namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory
noncomputable section

variable {Ψ : ℝ → Type*} (w : Setting Ψ)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem rep_inverseApprox_le (d : ℝ) (u : Test E) (z : Phase E) :
    ‖rep (inverseApprox w d u) z‖ ≤ ‖rep u z‖ := by
  rw [rep_inverseApprox,norm_smul,Real.norm_of_nonneg (tailMass_nonneg w d z)]
  exact mul_le_of_le_one_left (norm_nonneg _) (tailMass_le_one w d z)

theorem rep_inverseApprox_high {d τ : ℝ} (hd : 0 < d) (hτ : 0 ≤ τ)
    (u : Test E) (z : Phase E) (hη : tailRadius w.A d τ * w.N ≤ ‖z.2.2‖) :
    ‖rep (inverseApprox w d u) z‖ ≤ Real.exp (-τ*w.N) * ‖rep u z‖ := by
  rcases le_total |z.1| (1/4) with hz | hz
  · rw [rep_inverseApprox,norm_smul,Real.norm_of_nonneg (tailMass_nonneg w d z)]
    exact mul_le_mul_of_nonneg_right (tailMass_high w hd hτ z hz hη) (norm_nonneg _)
  · rw [rep_zero _ z hz,norm_zero]
    positivity

theorem inverseApprox_contraction (d : ℝ) (u : Test E) : ‖inverseApprox w d u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using (rep_norm_le (inverseApprox w d u) u zero_le_one
    (fun z _ => (rep_inverseApprox_le w d u z).trans_eq (one_mul _).symm))

end
end OnePatch.Angular.Calculus.Realization
