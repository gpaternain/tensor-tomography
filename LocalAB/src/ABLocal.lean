import ABMetric
import ABWeakSide

/-! Independence of the angular germ under changes of frame and
analytic angular chart. Only the inverse map at the mark is used. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ}
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ}
    {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}

/-- Here L converts components in the new orthonormal frame to components
in the old one. The pullback formula also works for general smooth L. -/
theorem Mixed.change_frame {m : ℕ} {d : VelocityChart E (Fin m → ℝ)}
    {q : E × (Fin m → ℝ)} {L : E → E →L[ℝ] E}
    (hu : Mixed u p) (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hL : ∀ᶠ x in 𝓝 q.1, ContDiffAt ℝ ∞ L x)
    (hx : q.1 = p.1) (hv : L q.1 (d.θ q.2).val = (c.θ p.2).val) :
    Mixed (fun z => u (z.1,c.radial (L z.1 (d.θ z.2).val))) q := by
  let F := fun z : E × (Fin m → ℝ) => L z.1 (d.θ z.2).val
  have hf : MixedMap F q := (MixedMap.of_analytic (p := q) (f := fun v => (d.θ v).val)
    (d.analytic q.2 (mem_univ _))).apply_smooth hL
  have hv' : F q = (c.θ p.2).val := hv
  have ha : AnalyticAt ℝ c.radial (F q) := hv'.symm ▸ hc
  have he : (q.1,c.radial (F q)) = p := by
    rw [hx,hv',show c.radial (c.θ p.2).val = p.2 by simpa using c.radial_smul p.2 one_pos]
  have hu' : Mixed u (q.1,c.radial (F q)) := by rw [he]; exact hu
  exact Mixed.pull (p := q) (a := id) (g := fun z => c.radial (F z))
    hu' (Eventually.of_forall fun _ => contDiffAt_id)
    (fun i => (hf.post ha) (ContinuousLinearMap.proj i))

namespace LocalAtlas
variable [Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1)]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a : Vel E}
    {z₀ : E × Coordinates E} {w : E × Coordinates E → ℝ} {r : ℝ}

/-- Fibrewise form of B in the original metric. No smooth dependence
of the one-sided tensor or of the chosen angular subsets is assumed. -/
theorem theoremB_fibre (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : z₀.1 ∈ U)
    (hu : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ w z ∧
      fderiv ℝ w z (field A U a z) = diag (f z.1) (field A U a z).1)
    (he : AngularBall w z₀ r)
    (side : ∀ᶠ x in 𝓝 z₀.1, s x < 0 → ∃ v ∈ ball z₀.2 r, ∃ b : E [×k]→L[ℝ] ℝ,
      ∀ᶠ t in 𝓝 v, w (x,t) = diag b (field A U a (x,t)).1)
    (hs : ∀ᶠ y in 𝓝 z₀.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s z₀.1 = 0) (hsd : fderiv ℝ s z₀.1 ≠ 0)
    (ht : fderiv ℝ s z₀.1 (field A U a z₀).1 = 0) :
    TensorGerm A U a k w z₀ := by
  refine theoremB dim ho hA hp hu he ?_ hs hs0 hsd ht
  have hside := he.tensor_side (k := k) (c := chart a) hs
  have aux : ∀ᶠ x in 𝓝 z₀.1, s x < 0 → ∃ v ∈ ball z₀.2 r,
      Regular ((chart a).tensorFields k) w (x,v) := by
    apply hside
    filter_upwards [side] with x hx
    intro hn
    obtain ⟨v,hv,b,hb⟩ := hx hn
    refine ⟨v,hv,b.compContinuousLinearMap (fun _ => metricFrame A U x),?_⟩
    filter_upwards [hb] with t h
    rw [h,field_base]
    rfl
  filter_upwards [aux,ho.eventually_mem hp] with x hx hx'
  intro hn
  obtain ⟨v,hv,hr⟩ := hx hn
  exact ⟨v,hv,(tensor_germ_iff (p := (x,v)) ho hA hx').mpr hr⟩

theorem theoremB_scalar_fibre (dim : 2 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hA : SmoothMetric A U) (hp : z₀.1 ∈ U)
    {g : E → ℝ}
    (hu : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ w z ∧ fderiv ℝ w z (field A U a z) = g z.1)
    (he : AngularBall w z₀ r)
    (side : ∀ᶠ x in 𝓝 z₀.1, s x < 0 → ∃ v ∈ ball z₀.2 r, ∀ᶠ t in 𝓝 v, w (x,t) = 0)
    (hs : ∀ᶠ y in 𝓝 z₀.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s z₀.1 = 0) (hsd : fderiv ℝ s z₀.1 ≠ 0)
    (ht : fderiv ℝ s z₀.1 (field A U a z₀).1 = 0) :
    ∀ᶠ z in 𝓝 z₀, w z = 0 :=
  theoremB_scalar dim ho hA hp hu he (he.zero_side hs side) hs hs0 hsd ht

#print axioms theoremB_fibre
#print axioms theoremB_scalar_fibre
#print axioms Mixed.change_frame

end LocalAtlas

end
end OnePatch.Physical.Geometry.Contour

