import MSBase
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Orthonormal angular coordinates with product Lebesgue measure. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Module
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure on E here is the metric volume fixed by the inner product. -/
theorem angular_frame {p : ℕ} (b : OrthonormalBasis (Fin p) ℝ E) :
    ∃ e : (Fin p → ℝ) → E, Continuous e ∧ (∀ η, ‖η‖ ≤ ‖e η‖) ∧
      MeasurePreserving e volume volume := by
  let i := (WithLp.equiv 2 (Fin p → ℝ)).symm
  refine ⟨b.repr.symm ∘ i,
    b.repr.symm.continuous.comp (PiLp.continuous_equiv_symm _ _),?_,
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_equiv_symm _)⟩
  intro η
  rw [Function.comp_apply,LinearIsometryEquiv.norm_map]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => PiLp.norm_apply_le (i η) j)

theorem exists_angular_frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ e : (Fin (finrank ℝ E) → ℝ) → E, Continuous e ∧ (∀ η, ‖η‖ ≤ ‖e η‖) ∧
      MeasurePreserving e volume volume :=
  angular_frame (stdOrthonormalBasis ℝ E)

end
end OnePatch.Angular.Calculus.Realization
