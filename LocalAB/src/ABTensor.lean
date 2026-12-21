import ABAnalytic
import ABMixed

/-! Expand the tensor in a fixed finite basis. Its coefficients are smooth
base functions and the angular factors are fixed real analytic functions.
No symmetry assumption on a multilinear representative is needed. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

theorem Mixed.tensor_trace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n k : ℕ} {p : E × (Fin n → ℝ)}
    {c : VelocityChart E (Fin n → ℝ)} {b : E → E [×k]→L[ℝ] ℝ}
    (hb : ContDiff ℝ ∞ b) : Mixed (c.tensorTrace b) p := by
  letI := Projection.finite (E := E) k ℝ
  let e := Module.finBasis ℝ (E [×k]→L[ℝ] ℝ)
  let ℓ := fun i => (e.coord i).toContinuousLinearMap
  have he (x : E) : ∑ i, ℓ i (b x) • e i = b x := e.sum_repr (b x)
  have eq : c.tensorTrace b = fun z => ∑ i, ℓ i (b z.1) * diag (e i) (c.θ z.2).val := by
    funext z
    have ht := congrArg (fun a : E [×k]→L[ℝ] ℝ => a (fun _ => (c.θ z.2).val)) (he z.1)
    simpa only [VelocityChart.tensorTrace,diag,ContinuousMultilinearMap.sum_apply,
      ContinuousMultilinearMap.smul_apply,smul_eq_mul] using ht.symm
  rw [eq]
  refine Mixed.sum Finset.univ (f := fun i z => ℓ i (b z.1) * diag (e i) (c.θ z.2).val) ?_
  intro i
  have hc : Mixed (fun z => ℓ i (b z.1)) p :=
    Mixed.base (b := ℓ i ∘ b) (Eventually.of_forall fun _ => ((ℓ i).contDiff.comp hb).contDiffAt)
  exact hc.mul (Mixed.of_analytic (c.tensor_analytic (e i) p.2 (mem_univ _)))

#print axioms Mixed.tensor_trace

end
end OnePatch.Physical.Geometry.Contour
