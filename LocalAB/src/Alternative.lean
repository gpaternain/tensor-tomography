import Obstruction

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]


variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

variable {K : Set E} (r : Chord K V W w₀ κ₀ c q)

/-- Pointwise angular analyticity with smooth base samples. -/
def AngularAt (t : ℝ) : Prop :=
  ∃ A : Set V, IsPreconnected A ∧ IsOpen A ∧ (r.γ t).2 ∈ A ∧
    (∀ v ∈ A, ∀ᶠ y in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ (fun x => r.w (x,v)) y) ∧
    (∀ᶠ x in 𝓝 (r.γ t).1, AnalyticOnNhd ℝ (fun v => r.w (x,v)) A)

/-- The inputs produced by the choice of support and interpolation. -/
def OneSided (t : ℝ) (A : Set V) (s : E → ℝ) (a : E → W) : Prop :=
  IsOpen A ∧ (r.γ t).2 ∈ A ∧
  (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ s x) ∧ s (r.γ t).1 = 0 ∧
  fderiv ℝ s (r.γ t).1 ≠ 0 ∧ fderiv ℝ s (r.γ t).1 (r.η t).1 = 0 ∧
  (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ a x) ∧
  (∀ᶠ x in 𝓝 (r.γ t).1, AnalyticOnNhd ℝ (fun v => r.w (x,v) - r.ev v (a x)) A) ∧
  (∀ᶠ x in 𝓝 (r.γ t).1, s x < 0 → ∀ v ∈ A, r.w (x,v) - r.ev v (a x) = 0)

def Failure (t : ℝ) : Prop :=
  ¬ AngularAt r t ∨ ∃ A s a, OneSided r t A s a ∧
    ¬ Nonempty (Representation μ ν r.w r.ev (r.γ t) a)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]

include m in
theorem failure_at {t : ℝ} (h : Isolated r.P r.w r.γ r.η t) : Failure μ ν r t := by
  by_cases hA : AngularAt r t
  · obtain ⟨A,ha,ho,hv,hsm,hv'⟩ := hA
    obtain ⟨hn,_,s,hs,hz,hds,htan,hside⟩ := h
    obtain ⟨a,hb,hzero,han⟩ := Global.fixed_patch ha ho hv r.sep r.pol r.repr hsm hv' hside
    refine Or.inr ⟨A,s,a,⟨ho,hv,hs,hz,hds,htan,hb,han,hzero⟩,?_⟩
    rintro ⟨u⟩
    exact hn (regular_of_representation μ ν m r.member hb u)
  · exact Or.inl hA

end
end OnePatch.Physical.Geometry.Contour
