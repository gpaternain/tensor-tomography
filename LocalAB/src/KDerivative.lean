import KMotion
import KRegular

/-! Pull back the differentiated equation to a full projective neighborhood.
The change of direction and its local inverse are needed only as maps of germs. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open SprayPatch (field speed dir)
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s} [FiniteDimensional ℝ E]

/-- The rank-(k+1) geodesic transport equation, expressed in the projective
coordinates of any adapted chart. The source field may depend on the base
without any regularity assumption. -/
theorem FrameTransport.degree_equation (T : FrameTransport c 0)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    {k : ℕ} {u : E × V → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧
      fderiv ℝ u z (T.X z) = f z.1 (fun _ => (c.θ z.2).val))
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry (C.weighted k u)) z) :
    ∀ᶠ z : Space Z × (ℝ × Z) in 𝓝 0,
      let A := T.coordinateAcceleration C.χ ∘ C.base
      fderiv ℝ (uncurry (C.weighted k u)) z (field A z) +
        ((k : ℂ) * (speed A z : ℂ)) * C.weighted k u z.1 z.2 =
        T.chartTensor C f z.1 (fun _ => dir z.2) := by
  let b := fun z : Space Z × (ℝ × Z) => (C.base z.1,C.dir z)
  let g := fun z : E × V => f z.1 (fun _ => (c.θ z.2).val)
  have ht : Tendsto b (𝓝 0) (𝓝 p) :=
    (C.back.comp continuousAt_fst.tendsto).prodMk_nhds C.backDir
  filter_upwards [ht.eventually (T.degree_motion (g := g) h hσ hu hs),
    T.weighted_recover h hσ hi,T.weighted_source h hσ hi f] with z hz he hf
  have hq : SprayPatch.normalize (T.forward C.χ (b z)) = z := he
  dsimp only at hz
  rw [hq] at hz
  exact hz.trans hf

end
end OnePatch.Physical.Geometry.Contour

