import NProjective
import SStrictResult

/-! Solenoidal injectivity in an orthonormal frame with n − 1 velocity
coordinates and 2(n − 1) coordinates on the space of rays. Here n ≥ 2,
provided that the indicated ray and velocity charts are available. -/

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]

variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]

include μ ν m in
/-- A rank-two theorem with geometric charts independent of the primitive. -/
theorem smooth_chords_injectiveN [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : SmoothPrimitive u)
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g})
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z) :
    ∀ x ∈ closure O, f x = 0 := by
  let chords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, GeodesicSegment K c (remainder s u) κ (atlas p) q :=
    fun p q hq hb =>
      let r := segments p q hq hb
      ⟨r.1,r.2.val.ofPrimitive r.2.property s P hg cover hf hσ.continuous hΓ.continuous hc hp hzero⟩
  apply analytic_injective μ ν m e vol hn hg cover hf hs weak hi hc hp P.continuous
    P.samples hz s hK hout κ hκ atlas chords (smooth_ivp _) dim
  intro p q hq hb r v T t ht his
  have hs₀ : ∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.σ x :=
    Filter.Eventually.of_forall fun _ => hσ.contDiffAt
  have hg₀ : ∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.Γ x :=
    Filter.Eventually.of_forall fun _ => hΓ.contDiffAt
  have joint (b) (C : ContactChart Z v.ev (r.γ t) b)
      (ad : ContactChart.Adapted v (r.γ t) b T.g.σ C) :
      JointChart (C.difference r.w 0) := by
    refine SprayPatchND.joint_at_mark T ad hs₀ hg₀ (hinv _) (P.chart s v _)
      (γ₀ := r.γ) (a := t) rfl ?_ his
    filter_upwards [isOpen_Ioo.eventually_mem ht] with τ hτ
    exact (chords p q hq hb).2.velocity τ (Ioo_subset_Icc_self hτ)
  obtain ⟨s₀,C₀,ad₀,_⟩ := T.initial_normal (r.γ t) hs₀ (hinv _) dim
  refine ⟨ad₀.angular (joint s₀ C₀ ad₀).extension,hs₀,hg₀,hinv _,?_⟩
  intro A b a h C ad _
  obtain ⟨_,_,_,_,_,_,ha,_⟩ := h
  exact T.extension_from_joint_chart ad a ha hs₀ (hinv _) (joint b C ad)

end
end OnePatch.Physical.Geometry.Contour

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]

variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

open OnePatch.RankTwo
variable {K : Set E}

variable {Q ι : Type} [FiniteDimensional ℝ E] [MeasurableSpace E] [Fintype ι]
    {f : E → RankTwo.Tensor E} {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}
    (e : Basis ι ℝ E) (vol : Measure O) [vol.IsOpenPosMeasure]

open BoundaryJet
/-- The primitive need only agree with the integrals on the original
rays. Its extension has no prescribed support or transport equation. -/
theorem boundary_injectiveN [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : SmoothPrimitive u)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g})
    : ∀ x ∈ closure O, f x = 0 := by
  have hn : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E from dim)
  obtain ⟨s⟩ := Projection.sampler (E := E) 1
  have jets := BoundaryJet.flat P s hg cover ho hf hσ hΓ hc hp hz
    (bd.hypersurface hn (fun x _ => hinv x)) rim_bd
  obtain ⟨u',⟨P'⟩,hp',hout,hzero⟩ := P.extend s hp hpaths hsub
    (fun x hx hb v hv j => jets j x ⟨hx,hb⟩ v hv)
  let T := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))
  have hT : Module.finrank ℝ E = 2 + Module.finrank ℝ T := by
    have ha : Module.finrank ℝ T = Module.finrank ℝ E - 2 := by simp [T]
    omega
  exact smooth_chords_injectiveN (Z := T)
    (Module.finBasis ℝ (Coord T)).addHaar volume (Module.finBasis ℝ (Site T)).addHaar
    e vol hn hg cover hf.continuous hs weak hi hc hp' P' hz s hK hout hzero
    hσ hΓ hinv κ hκ atlas segments hT

end
end OnePatch.Physical.Geometry.Contour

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

/-- The frame theorem. The no-conjugate-point input is
transversality of the angular derivatives of the label at distinct times. -/
theorem coordinates_injectiveN [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : 2 ≤ Module.finrank ℝ E)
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
    (dv : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (dh : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closure O, f x = 0 := by
  have hOK : closure O ⊆ K := hsub.trans interior_subset
  have hO := hK.of_isClosed_subset isClosed_closure hOK
  obtain ⟨u,hp,⟨P⟩⟩ := localU.assemble hO hpaths
  have hi := finite_energy e vol hf.continuous hK (subset_closure.trans hOK)
  apply boundary_injectiveN (V := V) e vol dim hg cover hf hs weak hi hc hp P hz ho bd
    rim_bd hpaths hK hsub hσ hΓ hinv κ hκ atlas
  intro p q hq hb
  apply Classical.choice
  obtain ⟨v,⟨S⟩⟩ := coords p q hq hb
  obtain ⟨T,hT⟩ := S.segment dv dh
  exact ⟨v,⟨T,hT⟩⟩

end
end OnePatch.Physical.Geometry.Contour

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

/-- The geometric inputs are independent of the tensor. Strictly convex
glancing is encoded by the paired endpoint times in Glancing.Boxes.
Nonconjugacy on the extension enters via RayCoordinates.transverse. -/
theorem frame_injectiveN [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f)
    (paths : ∀ q, Continuous (rayPoint γ q)) (boxes : Glancing.Boxes γ O)
    (hz : ray γ (Ray.eval f) = 0)
    (ho : IsOpen O) (bd : Defining O) (rim_bd : rim O ⊆ γ.bd)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (dv : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (dh : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closure O, f x = 0 := by
  have hc (q : Q) : Continuous (fun t => Ray.eval f (γ.path q t)) :=
    (Glancing.ambient_smooth hf).continuous.comp (paths q)
  have localU := boxes.local_primitive (Glancing.square_root_extension _) hf hc hz
  exact coordinates_injectiveN e vol dim hg cover hf hs weak hc localU hz ho bd rim_bd
    hpaths hK hsub hσ hΓ hinv κ hκ atlas dv dh coords

end
end OnePatch.Physical.Geometry.Contour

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

open BoundaryJet Glancing
open scoped RealInnerProductSpace

/-- Solenoidal injectivity under explicit geometric
hypotheses in an orthonormal frame. The original rays need no prescribed
glancing coordinates, primitive, exit times as functions of phase space,
or extension by zero. -/
theorem strict_frame_injectiveN [BorelSpace E] [IsFiniteMeasure vol] [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : ContDiff ℝ ∞ f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f)
    (paths : ∀ q, Continuous (rayPoint γ q))
    {R : ℝ} (length : ∀ q, γ.len q ≤ R)
    (hz : ray γ (Ray.eval f) = 0)
    {ρ : E → ℝ} (bd : StrictBoundary g ρ O) (ends : ∀ x, x ∈ γ.bd ↔ ρ x = 0)
    (skew : ∀ x v, ⟪v,g.Γ x v v⟫ = 0)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : IsCompact K) (hsub : closure O ⊆ interior K)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (dv : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (dh : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V)
    (coords : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      ∃ c : VelocityChart E V, Nonempty (RayCoordinates K g c κ (atlas p) q)) :
    ∀ x ∈ closure O, f x = 0 := by
  have hOK : closure O ⊆ K := hsub.trans interior_subset
  have hO := hK.of_isClosed_subset isClosed_closure hOK
  obtain ⟨φ,hφ,_,hc,hu,ode⟩ :=
    ambient_flow hg paths hO hpaths hσ hΓ skew
  have boxes := boxes_of_flow bd (fun x => (ends x).mp) length hpaths hσ hφ hc hu ode
  have ho : IsOpen O := by
    rw [show O = ρ ⁻¹' Iio (0:ℝ) from Set.ext bd.2.1]
    exact isOpen_Iio.preimage bd.1.continuous
  exact frame_injectiveN e vol dim hg cover hf hs weak paths boxes hz ho bd.defining
    (fun x hx => (ends x).mpr ((bd.rim_iff x).mp hx)) hpaths hK hsub hσ hΓ hinv
    κ hκ atlas dv dh coords

end
end OnePatch.Physical.Geometry.Contour
