import PMRecover
import PMRealize

/-! Multiplication by a real function with temperate derivatives which
depends only on time in a collar acts on the original test space. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

theorem preserves_collar {a : ℝ × E → E → ℝ}
    (ha : HasTemperateGrowth (fun z : Phase E => a (z.1,z.2.1) z.2.2))
    {r : ℝ} (hr : r < 1/4)
    (h : ∀ t : ℝ, r < |t| → ∃ c : ℝ, ∀ x q, a (t,x) q = c) :
    PreservesPhysical a := by
  intro v
  obtain ⟨G,hG,e⟩ := raw_schwartz (rep v) (fun t ht z => rep_zero v (t,z) ht)
  let H : 𝓢(Phase E,ℂ) := SchwartzMap.bilinLeftCLM
    (ContinuousLinearMap.lsmul ℝ ℝ).flip ha G
  have eq (t : ℝ) (z : E × E) :
      H (t,z) = (a (t,z.1) z.2 : ℂ) * rawPhysical (rep v) t z := by
    change a (t,z.1) z.2 • G (t,z) = _
    rw [e,Complex.real_smul]
  have hH : SlabZero H := by
    intro t ht z
    rw [eq,← e,hG t ht,mul_zero]
  obtain ⟨F,_,hF⟩ := raw_preimage H hH
  have hin : Inside F := by
    intro z hz
    have hc : Continuous (fun y : Phase E => |y.1|) := continuous_abs.comp continuous_fst
    have ht : ∀ᶠ y : Phase E in 𝓝 z, r < |y.1| :=
      hc.continuousAt.eventually (lt_mem_nhds (hr.trans_le hz))
    filter_upwards [ht,inside v z hz] with y hy he
    obtain ⟨c,hc'⟩ := h y.1 hy
    have hl (u : E × E) : rawPhysical F y.1 u = (c:ℂ) * rawPhysical (rep v) y.1 u := by
      rw [hF,eq,hc']
    exact (raw_scalar_slice hl y.2).trans (by rw [he,mul_zero])
  refine ⟨identify E ⟨F,hin⟩,?_⟩
  rintro ⟨t,x⟩ q
  rw [physical_raw,physical_raw,rep_identify]
  change physicalFactor E * rawPhysical F t (x,q) = _
  rw [hF,eq,mul_left_comm]

end
end OnePatch.Angular.Calculus.Realization
