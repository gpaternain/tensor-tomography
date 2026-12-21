import ConeIncoming
import RChartPrepared

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 350000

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


/-- Joint extension near a single adapted contact, without cutoffs or any cell estimate. -/
def SingleExtension (F : Space Z → ℝ × Z → ℂ) : Prop :=
  ∃ (T ρ r : ℝ) (P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ)
    (k : ℕ) (L : (ℝ × Z) →L[ℝ] (Fin k → ℂ)) (W : Space Z × (Fin k → ℂ) → ℂ),
    Extension T ρ r F P L W

/-- Local implication to be proved by the contour transform of the
projective equation. The acceleration has the physical sign. -/
def BoxFrame.Transfer (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] : Prop :=
  ∀ {k n : ℕ} {T ρ r : ℝ} {F : Space Z → ℝ × Z → ℂ}
    {P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ}
    {L : (ℝ × Z) →L[ℝ] (Fin k → ℂ)} {W : Space Z × (Fin k → ℂ) → ℂ}
    {D : Fin n → Z} {e : Z →ₗ[ℝ] (Fin n → ℝ)} {A : Acceleration Z}
    {B : Space Z → Space Z →ₗ[ℝ] Space Z →ₗ[ℝ] ℂ},
    BoxFrame.Ortho D e → ∀ hA : ContDiff ℝ ∞ A,
      (∀ x u v, A x u v = A x v u) → (∀ u v, (A 0 u v).2 = 0) →
      Extension T ρ r F P L W → MarkedEquation r F A B →
      ∃ c : ℝ, 0 < c ∧ c ≤ 1/20000000 ∧ BoxFrame.LocalEquation D e hA L W T 2 c

include μ ν m in
/-- Conditional reduction with one extension in each normal chart and the local transfer implication. -/
theorem scaled_injective [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : RankTwo.Symmetric f) (weak : Weak e vol γ g f) (hi : Integrable (energy e f) vol)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (hz : ray γ (Ray.eval f) = 0) (s : Sampler E 1)
    (hK : IsCompact K) (hout : ∀ x ∉ K, ∀ v, u (x,v) = 0)
    (κ : E × Vel E → G) (hκ : ContinuousOn κ (K ×ˢ univ))
    (atlas : ∀ p : G, Atlas.Patch G H p)
    (segments : ∀ p, ∀ q ∈ κ '' (K ×ˢ univ), (atlas p).block ∈ 𝓝 q →
      Σ c : VelocityChart E V, GeodesicSegment K c (remainder s u) κ (atlas p) q)
    (ivp : SmoothIVP (Site Z))
    (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z) (transfer : BoxFrame.Transfer Z)
    (analysis : ∀ p q, ∀ hq : q ∈ κ '' (K ×ˢ univ), ∀ hi : (atlas p).block ∈ 𝓝 q,
      let r := (incoming_chords s hK hout hsm κ hκ atlas segments).charts p q hq hi
      let v := (segments p q hq hi).1
      let T := (segments p q hq hi).2.transport
      ∀ t ∈ Ioo r.a r.b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular r.P r.w (r.γ u)) →
        AngularAt r t ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.σ x) ∧
        (∀ᶠ x in 𝓝 (r.γ t).1, ContDiffAt ℝ ∞ T.g.Γ x) ∧
        (T.g.σ (r.γ t).1).IsInvertible ∧
        ∀ A b a, OneSided r t A b a →
          ∀ C : ContactChart Z v.ev (r.γ t) b, ContactChart.Adapted v (r.γ t) b T.g.σ C →
            T.NormalAt C.χ (r.γ t).1 → SingleExtension (C.difference r.w a)) :
    ∀ x ∈ closure O, f x = 0 := by
  apply cone_injective μ ν m e vol hn hg cover hf hs weak hi hc hp hu hsm hz s hK hout
    κ hκ atlas segments ivp
  intro p q hq hblock r v T t ht his
  obtain ⟨ang,hσ,hΓ,hinv,aux⟩ := analysis p q hq hblock t ht his
  refine ⟨ang,hσ,hΓ,hinv,?_⟩
  intro A b a h
  have h' := h
  obtain ⟨_,_,hb,hz',hne,htan,ha,_⟩ := h'
  have tan : fderiv ℝ b (r.γ t).1 (T.g.σ (r.γ t).1 (v.θ (r.γ t).2).val) = 0 := by
    rw [← T.base (r.γ t)]
    exact htan
  obtain ⟨C,ad,norm⟩ := T.exists_normal (r.γ t) b hσ hinv dim hb hz' hne tan
  obtain ⟨Γ,hA⟩ := T.realize ad norm hσ hΓ hinv
  obtain ⟨T₀,ρ,r',P,k,L,W,g'⟩ := aux A b a h C ad norm
  obtain ⟨B,r₀,hr₀,hsmall,eq⟩ := T.realized_cone ad a ha hσ hA g'
  obtain ⟨D,ε,o⟩ := BoxFrame.standard Z
  obtain ⟨c,hc,hc',heq⟩ := transfer o hA.smooth hA.swap hA.zero
    (g'.restrict_base hr₀ hsmall) eq
  refine ⟨C,ad,?_⟩
  intro δ hδ
  have gr := g'.restrict_base (lt_min hδ g'.patch) (min_le_right _ _)
  exact ⟨T₀,ρ,min δ r',P,k,L,W,min_le_left _ _,gr,
    BoxFrame.problem μ ν o hA.zero gr hc hc' heq⟩

end
end OnePatch.Physical.Geometry.Contour
