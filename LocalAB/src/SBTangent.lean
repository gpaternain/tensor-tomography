import SCPrimitive

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry

open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace BoundaryJet
open OnePatch.Projection OnePatch.Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rim (O : Set E) : Set E := {x | x ∈ closure O ∧ closure O ∉ 𝓝 x}

/-- Tangent vectors are velocities of curves in the boundary. The two
normalizations are in the original velocity frame. -/
def Hypersurface (O : Set E) (g : RankTwo.Frame E) : Prop :=
  ∀ x ∈ rim O, ∃ (l : E →L[ℝ] ℝ) (e : E) (u : Vel E),
    l (g.σ x e) = 1 ∧ l (g.σ x u.val) = 0 ∧
    ∀ a : E, l a = 0 → ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c a 0 ∧
      ∀ᶠ t in 𝓝 0, c t ∈ rim O

theorem tangent_zero {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} {x v : E} (hv : v ≠ 0) (l : E →L[ℝ] ℝ)
    (lift : ∀ a : E, l a = 0 → ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c a 0 ∧
      ∀ᶠ t in 𝓝 0, c t ∈ rim O)
    {B : E × E → F} (hd : DifferentiableAt ℝ B (x,v))
    (hB : ∀ y ∈ rim O, ∀ w : E, w ≠ 0 → B (y,w) = 0)
    (b : E × E) (hb : l b.1 = 0) :
    fderiv ℝ B (x,v) b = 0 := by
  obtain ⟨c,hc,dc,hr⟩ := lift b.1 hb
  let w : ℝ → E := fun t => v + t • b.2
  have hw : w 0 = v := by simp [w]
  have dw : HasDerivAt w b.2 0 := by
    simpa [w] using ((hasDerivAt_id' (0:ℝ)).smul_const b.2).const_add v
  let z := fun t => (c t,w t)
  have hz : z 0 = (x,v) := by simp [z,hc,hw]
  have dz : HasDerivAt z b 0 := dc.prodMk dw
  have he : B ∘ z =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hr,dw.continuousAt.eventually_ne (hw.trans_ne hv)] with t ht ht'
    exact hB _ ht _ ht'
  rw [← hz] at hd ⊢
  exact (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) dz).unique
    ((hasDerivAt_const (0:ℝ) (0:F)).congr_of_eventuallyEq he)

end BoundaryJet

end
end OnePatch.Physical.Geometry.Contour
