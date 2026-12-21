import ROperators
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

/- A transform equal to a scalar multiplier outside a smaller time slab
preserves the support condition even if it is nonlocal in both frequencies. -/
omit [SecondCountableTopology E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))] in
theorem collar_invariant (A : 𝓢(Phase E, ℂ) →ₗ[ℝ] 𝓢(Phase E, ℂ))
    {r : ℝ} (hr : r < 1/4)
    (h : ∀ u z, r < |z.1| → u z = 0 → A u z = 0) (u) (hu : Inside u) : Inside (A u) := by
  intro z hz
  have ht : Continuous (fun x : Phase E => |x.1|) := continuous_abs.comp continuous_fst
  have hl : ∀ᶠ x : Phase E in 𝓝 z, r < |x.1| :=
    ht.continuousAt.eventually (lt_mem_nhds (hr.trans_le hz))
  filter_upwards [hl,hu z hz] with x hx he
  exact h u x hx he

def onCollar (A : 𝓢(Phase E, ℂ) →ₗ[ℝ] 𝓢(Phase E, ℂ))
    {r : ℝ} (hr : r < 1/4)
    (h : ∀ u z, r < |z.1| → u z = 0 → A u z = 0) : Module.End ℝ (Test E) :=
  liftTest A (collar_invariant A hr h)

theorem onCollar_rep (A : 𝓢(Phase E, ℂ) →ₗ[ℝ] 𝓢(Phase E, ℂ))
    {r : ℝ} (hr : r < 1/4)
    (h : ∀ u z, r < |z.1| → u z = 0 → A u z = 0) (v : Test E) :
    rep (onCollar A hr h v) = A (rep v) := rep_liftTest A _ v

end
end OnePatch.Angular.Calculus.Realization
