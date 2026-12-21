import IVSpace
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Topology.Connected.Clopen

/-! The punctured product of two unit spheres. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem vel_connected (dim : Module.finrank ℝ E = 3) : PreconnectedSpace (Vel E) := by
  have h : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank,dim]
    norm_num
  apply isPreconnected_iff_preconnectedSpace.mp
  have he : {v : E | ‖v‖ = 1} = Metric.sphere (0:E) 1 :=
    Set.ext fun x => by simp [Metric.mem_sphere]
  change IsPreconnected {v : E | ‖v‖ = 1}
  rw [he]
  exact isPreconnected_sphere h _ _

private theorem vel_other (dim : Module.finrank ℝ E = 3) (v : Vel E) :
    ∃ w : Vel E, w ≠ v := by
  obtain ⟨w,hw⟩ := missing_pole dim (fun _ => v.val) contDiff_const
  exact ⟨w,fun h => hw 0 (congrArg Subtype.val h.symm)⟩

/-- Two coordinate slices in the punctured product join an arbitrary
pair of directions to a common pair of reference directions. -/
theorem raySpace_connected (dim : Module.finrank ℝ E = 3) (q₀ : Vel E × Vel E) :
    PreconnectedSpace (RaySpace q₀) := by
  letI := vel_connected dim
  obtain ⟨a,ha⟩ := vel_other dim q₀.1
  obtain ⟨b,hb⟩ := vel_other dim q₀.2
  let V := fun a : Vel E => range (fun b : Vel E => (a,b))
  let H := fun b : Vel E => range (fun a : Vel E => (a,b))
  have vc (a : Vel E) : IsPreconnected (V a) :=
    isPreconnected_range (continuous_const.prodMk continuous_id)
  have hc (b : Vel E) : IsPreconnected (H b) :=
    isPreconnected_range (continuous_id.prodMk continuous_const)
  have vs (x : Vel E) (hx : x ≠ q₀.1) : V x ⊆ {q | q ≠ q₀} := by
    rintro _ ⟨y,rfl⟩ h
    exact hx (congrArg Prod.fst h)
  have hs (y : Vel E) (hy : y ≠ q₀.2) : H y ⊆ {q | q ≠ q₀} := by
    rintro _ ⟨x,rfl⟩ h
    exact hy (congrArg Prod.snd h)
  apply isPreconnected_iff_preconnectedSpace.mp
  apply isPreconnected_of_forall (a,b)
  rintro ⟨x,y⟩ h
  by_cases hx : x = q₀.1
  · have hy : y ≠ q₀.2 := fun he => h (Prod.ext hx he)
    exact ⟨V a ∪ H y,union_subset (vs a ha) (hs y hy),Or.inl ⟨b,rfl⟩,Or.inr ⟨x,rfl⟩,
      IsPreconnected.union (a,y) ⟨y,rfl⟩ ⟨a,rfl⟩ (vc a) (hc y)⟩
  · exact ⟨H b ∪ V x,union_subset (hs b hb) (vs x hx), Or.inl ⟨a,rfl⟩,Or.inr ⟨y,rfl⟩,
      IsPreconnected.union (x,b) ⟨x,rfl⟩ ⟨b,rfl⟩ (hc b) (vc x)⟩

theorem raySpace_noncompact (dim : Module.finrank ℝ E = 3) (q₀ : Vel E × Vel E) :
    NoncompactSpace (RaySpace q₀) := by
  letI := vel_connected dim
  obtain ⟨a,ha⟩ := vel_other dim q₀.1
  constructor
  intro h
  have hK : IsCompact {q : Vel E × Vel E | q ≠ q₀} := by
    have hm := h.image (continuous_subtype_val (p := fun q => q ≠ q₀))
    rw [image_univ,Subtype.range_val] at hm
    exact hm
  have hcl : IsClopen {q : Vel E × Vel E | q ≠ q₀} :=
    ⟨hK.isClosed,isOpen_ne_fun continuous_id continuous_const⟩
  have hu := hcl.eq_univ ⟨(a,q₀.2),fun h => ha (congrArg Prod.fst h)⟩
  have hp : q₀ ∈ {q : Vel E × Vel E | q ≠ q₀} := hu.symm ▸ mem_univ _
  exact hp rfl

end
end OnePatch.Physical.Geometry.Contour

