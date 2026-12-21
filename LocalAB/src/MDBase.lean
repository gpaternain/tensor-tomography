import MDLaplacian
import MRContract

/-! Local annihilation of quadratic slope germs by the residue.
The conclusion holds on a neighbourhood, for each fixed base point. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]
  {Ψ : ℝ → Type*} (w : Setting Ψ)

theorem baseB_pow_local_zero (v : Test E) (y : ℝ × E) (q : E)
    (h : ∀ᶠ z in 𝓝 q, physical v y z = 0) (n : ℕ) :
    physical (action w ((baseB E Ψ)^n) v) y q = 0 := by
  rw [B_binomial, physical_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hz := (qLap_pow_of_local_zero w v y q h j).self_of_nhds
  rw [binomialPiece,physical_smul,Pi.smul_apply,Pi.smul_apply,physical_exp_pow,
    hz,mul_zero,smul_zero]

private theorem smul_zero_value (c : ℝ) (v : Test E) (y : ℝ × E) (q : E)
    (h : physical v y q = 0) : physical (c • v) y q = 0 := by
  rw [physical_smul, Pi.smul_apply, Pi.smul_apply, h, smul_zero]

theorem scaled_baseB_pow_local_zero (c : ℝ) (v : Test E) (y : ℝ × E) (q : E)
    (h : ∀ᶠ z in 𝓝 q, physical v y z = 0) (n : ℕ) :
    physical (c • action w ((baseB E Ψ)^n) v) y q = 0 :=
  smul_zero_value c _ y q (baseB_pow_local_zero w v y q h n)

theorem polynomial_input_zero (v : Test E) (y : ℝ × E) (q : E) (h : QuadraticAt v y q) :
    ∀ᶠ z in 𝓝 q,
      physical (action w ((expOp E Ψ)^2 * (qLap E Ψ)^2) v) y z = 0 := by
  filter_upwards [qLap_sq_of_quadratic w v y q h] with z hz
  rw [act_pair, physical_exp_pow, hz, mul_zero]

end
end OnePatch.Angular.Calculus.Realization
