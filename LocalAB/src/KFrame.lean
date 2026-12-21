import KChord
import KOneSide
import KPrimitive
import AllRanks

/-! Reuse the same finite geodesic segments at every positive rank.
The exceptional set for each choice of interpolation is contained in
the prescribed compact set. The one-sided theorem supplies continuation
at every isolated marked point required by the global reduction. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Boundary OnePatch.Projection OnePatch.Ray OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096

variable {E V G H Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : E × Vel E → ℝ} {K O : Set E} {k : ℕ}
    {f : E → E [×(k+1)]→L[ℝ] ℝ} {γ : Ray.Family E Q} {g : RankTwo.Frame E}

theorem tensor_support (s : Sampler E k) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0) :
    ∀ x ∉ K, ∀ v, remainder s u (x,v) = 0 := by
  intro x hx v
  change u (x,v) - traceMap E k (s.lift (fun i => u (x,i.val))) v = 0
  rw [hout x hx,show (fun i : s.points => u (x,i.val)) = 0 from funext (fun i => hout _ hx _),
    map_zero,map_zero, Pi.zero_apply, sub_zero]

/-- Vanishing of the remainder is independent of the chosen sampler. -/
theorem change_sampler (s t : Sampler E k)
    (hz : ∀ x ∉ K, ∀ v, remainder s u (x,v) = 0) :
    ∀ x ∉ K, ∀ v, remainder t u (x,v) = 0 := by
  intro x hx v
  have he : (fun y => u (x,y)) = traceMap E k (s.coeff (fun y => u (x,y))) :=
    funext fun y => sub_eq_zero.mp (hz x hx y)
  apply sub_eq_zero.mpr
  change (fun y => u (x,y)) v = t.proj (fun y => u (x,y)) v
  exact congrFun (show (fun y => u (x,y)) = t.proj (fun y => u (x,y)) by
    rw [he]; exact (t.fixes _).symm) v

variable [FiniteDimensional ℝ E]

theorem tensor_extension
    {U : Submodule ℝ (E [×k]→L[ℝ] ℝ)} (hU : IsCompl (LinearMap.ker (traceMap E k)) U)
    (dim : 2 ≤ Module.finrank ℝ E) (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : TensorPrimitive k u) (s : Sampler E k)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g}) :
    Nonempty (Reduction.Extension G H V U s u) := by
  have out := tensor_support s hout
  have inside := outside_tensor_support (k := k) hK.isClosed out
  refine ⟨⟨K,hK,hout,κ,hκ.mono inside,atlas,?_⟩⟩
  intro p q hq hblock
  obtain ⟨c,S,he⟩ := segments p q (Set.image_mono inside hq) hblock
  have hσ' : ContDiff ℝ ∞ S.transport.g.σ := he.symm ▸ hσ
  have hΓ' : ContDiff ℝ ∞ S.transport.g.Γ := he.symm ▸ hΓ
  have hi : ∀ x, (S.transport.g.σ x).IsInvertible := he.symm ▸ hinv
  obtain ⟨b,hb⟩ := P.equation S.transport he s hg cover hf hσ.continuous hΓ.continuous hc hp hzero
  have hd := P.differentiable s S.transport
  refine ⟨S.toTensorChart hU hK.isClosed out (P.normalize s).samples hd hb dim
    hσ' hΓ' hi (P.chart s c) ?_⟩
  intro t ht his A ho hv a ha r hz hs hs0 hsd htan
  let Z := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2))
  have hZ : Module.finrank ℝ E = 2 + Module.finrank ℝ Z := by
    have ha' : Module.finrank ℝ Z = Module.finrank ℝ E - 2 := by simp [Z]
    omega
  exact S.transport.tensor_cross (Z := Z) (p := S.path t) (u := remainder s u ∘ c.lift)
    (s := r) (f := b) (γ₀ := S.path) (a := t)
    (Module.finBasis ℝ (Coord Z)).addHaar volume (Module.finBasis ℝ (Site Z)).addHaar hZ
    (Eventually.of_forall fun _ => hσ'.contDiffAt) (Eventually.of_forall fun _ => hΓ'.contDiffAt)
    (hi _) (P.chart s c _) (Eventually.of_forall fun z => ⟨hd z,hb z⟩) rfl
    ((isOpen_Ioo.eventually_mem ht).mono fun r hr => S.velocity r (Ioo_subset_Icc_self hr)) his
    (Eventually.of_forall fun v => Eventually.of_forall fun _ =>
      ((P.normalize s).samples (c.θ v)).contDiffAt) ho hv ha hz hs hs0 hsd htan

variable [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]

/-- An arbitrary-rank potential from an extended smooth primitive. -/
theorem tensor_chords_potential (dim : 2 ≤ Module.finrank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : ∀ x ∈ O, Polarization.Symmetric (f x))
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (P : TensorPrimitive k u)
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E k)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (hzero : ∀ x ∉ closure O, ∀ v, Ray.remainder s u (x,v) = 0)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hinv : ∀ x, (g.σ x).IsInvertible)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, {S : GeodesicSegment K c 0 κ (atlas p) q // S.transport.g = g}) :
    ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
      (∀ x ∈ γ.bd, a x = 0) ∧ EqOn f (Covariant.ds g a) O := by
  letI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ E from dim)
  letI := Projection.finite (E := E) k ℝ
  obtain ⟨U,hU⟩ := (LinearMap.ker (traceMap E k)).exists_isCompl
  refine Covariant.potential (G := G) (H := H) (V := V) (W := U)
    hn f hg cover hs hc hp P.continuous P.samples ?_ hz
  intro t _
  exact tensor_extension hU dim hg cover hf hc hp P t hK hout (change_sampler s t hzero)
    hσ hΓ hinv κ hκ atlas segments

end
end OnePatch.Physical.Geometry.Contour
