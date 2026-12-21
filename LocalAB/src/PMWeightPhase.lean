import PMUnits
import RWindow

/-! Scalar phases with a constant background. No uniform control over the
parameter family is needed for the algebraic realization of these weights. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-- A smooth, compactly supported perturbation of a constant, depending
only on time in a collar of the endpoints. -/
structure CompactPhase (a : ℝ × E → E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (fun z : Phase E => a (z.1,z.2.1) z.2.2)
  background : ∃ c : ℝ, HasCompactSupport (fun z : Phase E => a (z.1,z.2.1) z.2.2 - c)
  collar : ∃ r : ℝ, r < 1/4 ∧ ∀ t : ℝ, r < |t| → ∃ c : ℝ, ∀ x q, a (t,x) q = c

def slopeGradient (a : ℝ × E → E → ℝ) (y : ℝ × E) (q : E) : E :=
  ∑ i, fderiv ℝ (a y) q (stdOrthonormalBasis ℝ E i) • stdOrthonormalBasis ℝ E i

variable {a : ℝ × E → E → ℝ}

theorem slopeGradient_eq (y : ℝ × E) (q : E) :
    innerSL ℝ (slopeGradient a y q) = fderiv ℝ (a y) q := by
  ext v
  let b := stdOrthonormalBasis ℝ E
  let L := fderiv ℝ (a y) q
  change ⟪∑ i, L (b i) • b i,v⟫ = L v
  have he := congrArg L (b.sum_repr' v)
  rw [map_sum] at he
  rw [sum_inner]
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,map_smul,smul_eq_mul,mul_comm]

theorem CompactPhase.hasDeriv (ha : CompactPhase a) (y : ℝ × E) (q : E) :
    HasFDerivAt (a y) (innerSL ℝ (slopeGradient a y q)) q := by
  rw [slopeGradient_eq]
  have he : ContDiff ℝ ∞ (fun q : E => ((y.1,y.2,q) : Phase E)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hd : ContDiff ℝ ∞ (a y) := ha.smooth.comp he
  exact (hd.differentiable (by simp) q).hasFDerivAt

theorem slopeGradient_norm (y : ℝ × E) (q : E) :
    ‖slopeGradient a y q‖ = ‖fderiv ℝ (a y) q‖ :=
  by rw [← innerSL_apply_norm (𝕜 := ℝ) (slopeGradient a y q),slopeGradient_eq]

omit [FiniteDimensional ℝ E] in
theorem CompactPhase.temperate (ha : CompactPhase a) :
    HasTemperateGrowth (fun z : Phase E => a (z.1,z.2.1) z.2.2) := by
  obtain ⟨c,hc⟩ := ha.background
  have h : HasTemperateGrowth (fun z : Phase E => a (z.1,z.2.1) z.2.2 - c) := by
    have hs := ha.smooth.sub (contDiff_const (c := c))
    refine ⟨hs,fun n => ?_⟩
    have hi := (hc.iteratedFDeriv n).isCompact_range (hs.continuous_iteratedFDeriv
      (m := n) (mod_cast le_top))
    obtain ⟨C,hC⟩ := hi.exists_bound_of_continuousOn continuous_id.continuousOn
    exact ⟨0,C,fun z => by simpa using hC _ (Set.mem_range_self z)⟩
  simpa only [sub_add_cancel] using temp_add h (HasTemperateGrowth.const c)

omit [FiniteDimensional ℝ E] in
theorem CompactPhase.comp (ha : CompactPhase a) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    CompactPhase (fun y q => f (a y q)) := by
  refine ⟨hf.comp ha.smooth,?_,?_⟩
  · obtain ⟨c,hc⟩ := ha.background
    refine ⟨f c, HasCompactSupport.of_support_subset_isCompact hc ?_⟩
    intro z hz
    refine subset_tsupport _ ?_
    change a (z.1,z.2.1) z.2.2 - c ≠ 0
    exact fun h => hz (sub_eq_zero.mpr (congrArg f (sub_eq_zero.mp h)))
  obtain ⟨r,hr,h⟩ := ha.collar
  refine ⟨r,hr,fun t ht => ?_⟩
  obtain ⟨c,hc⟩ := h t ht
  exact ⟨f c,fun x q => congrArg f (hc x q)⟩

end
end OnePatch.Angular.Calculus.Realization
