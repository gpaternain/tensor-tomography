import SBoundary
import SNSegment
import SCGlobal

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

variable {E V : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]



variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}


open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]



open BoundaryJet

omit [vol.IsOpenPosMeasure] in
theorem finite_energy [BorelSpace E] [IsFiniteMeasure vol]
    (hf : Continuous f) (hK : IsCompact K) (ho : O ⊆ K) :
    Integrable (energy e f) vol := by
  have he := energy_continuous (O := O) e hf
  let b := energy (O := (univ : Set E)) e f
  let j := fun x : E => (⟨x,mem_univ _⟩ : (univ : Set E))
  have hb : Continuous (b ∘ j) := (energy_continuous e hf).comp
    (continuous_id.subtype_mk (fun _ => mem_univ _))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  exact (integrable_const C).mono' he.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC x.val (ho x.property))

/-- The three-dimensional frame theorem. The no-conjugate-point input is
transversality of the angular derivatives of the label at distinct times. -/
theorem coordinates_injective [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : Module.finrank ℝ E = 3)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) 
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (localU : LocalPrimitive γ (Ray.eval f) O)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (dv : Module.finrank ℝ V = 2) (dh : Module.finrank ℝ H = 4)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closure O, f x = 0 := by
  have hOK : closure O ⊆ K := hsub.trans interior_subset
  have hO := hK.of_isClosed_subset isClosed_closure hOK
  obtain ⟨u,hp,⟨P⟩⟩ := localU.assemble hO hpaths
  have hi := finite_energy e vol hf.continuous hK (subset_closure.trans hOK)
  apply boundary_injective (V := V) e vol dim hg cover hf hs weak hi hc hp P hz ho bd
    rim_bd hpaths hK hsub hσ hΓ hinv κ hκ atlas
  intro p q hq hb
  apply Classical.choice
  obtain ⟨v,⟨S⟩⟩ := coords p q hq hb
  obtain ⟨T,hT⟩ := S.segment (by omega) (by omega)
  exact ⟨v,⟨T,hT⟩⟩

end
end OnePatch.Physical.Geometry.Contour
