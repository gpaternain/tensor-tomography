import RankLine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A coefficient field smooth near one point has a smooth representative
on the ambient vector space. -/
namespace OnePatch.Physical.Geometry.Contour
open Metric Filter Topology
open scoped ContDiff
noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → W} {p : E}

theorem smooth_germ (h : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) :
    ∃ g : E → W, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 p] g := by
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp h
  let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b x • f x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ closedBall p r
    · exact b.contDiff.contDiffAt.smul (show ContDiffAt ℝ ∞ f x from hsub hx)
    · apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have hz : b y = 0 := b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hy)).le
      exact (congrArg (· • f y) hz).trans (zero_smul ℝ _)
  · filter_upwards [b.eventuallyEq_one] with x hx
    rw [show b x = 1 from hx,one_smul]

end
end OnePatch.Physical.Geometry.Contour
