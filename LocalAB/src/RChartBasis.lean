import RChartScalar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Orthonormal bases supply all the block coordinate hypotheses. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

def coords (b : OrthonormalBasis ι ℝ V) : V →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi (fun j => (innerSL ℝ (b j)).toLinearMap)

theorem orthogonal [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) : Ortho b (coords b) := by
  refine ⟨?_,?_,b.sum_repr'⟩
  · intro x
    change ∑ i, ⟪b i,x⟫^2 = ‖x‖^2
    simpa only [Real.norm_eq_abs,sq_abs] using b.sum_sq_norm_inner x
  · intro k j
    change ⟪b j,b k⟫ = _
    rw [← b.repr_apply_apply,b.repr_self]
    simp [EuclideanSpace.single_apply,eq_comm]

theorem standard (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : ∃ (E : Fin (Module.finrank ℝ V) → V)
      (e : V →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)), Ortho E e :=
  ⟨_,_,orthogonal (stdOrthonormalBasis ℝ V)⟩

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
