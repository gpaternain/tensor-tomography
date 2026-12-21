import IRTimeInward
import IRTimeSmooth
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

/-- An escaping unit orbit through an interior point determines smooth entry
and exit times, a smooth inward entry label, and exact translation laws. -/
theorem times_spec [FiniteDimensional ℝ E]
    (hs : ContDiff ℝ ∞ φ) (h0 : ∀ z, φ (0,z) = z)
    (hv : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖)
    (law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z))
    (ode : ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closure O →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ r in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (r,z))) r)
    (he : Escape φ ρ) (hσ : ContDiff ℝ ∞ g.σ)
    (bd : StrictBoundary g ρ O) {z : E × E} (hz : z.1 ∈ O) (hu : ‖z.2‖ = 1) :
    TimesSpec g φ ρ z := by
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := he z ((bd.2.1 _).mp hz) hu
  have h₀ : ρ (φ (0,z)).1 < 0 := by rw [h0]; exact (bd.2.1 _).mp hz
  have speed (s : ℝ) : ‖(φ (s,z)).2‖ = 1 := (hv s z).trans hu
  have strict := strict_zeros bd hσ hs speed (fun s hx => ode s z hx (speed s))
  have hseg := (segment_between hs.continuous bd.1.continuous hl hr h₀ h₁ h₂).2.2
  have smooth := smooth_times hs bd.1 strict hl hr h₀ h₁ h₂
  refine ⟨hseg, smooth, ?_, ?_, hseg.move law, hseg.fixed law⟩
  · exact hs.contDiffAt.comp z (smooth.fst.prodMk contDiffAt_id)
  · have hx := (bd.2.2.1 _).mpr hseg.2.2.1.le
    exact inward_entry hs bd.1 strict hseg (ode _ z hx (speed _)).self_of_nhds


end
end OnePatch.Physical.Geometry.Contour.RayBall
