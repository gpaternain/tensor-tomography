import Lifts

/-! The global implication with explicit hypotheses, valid for the
integral of any positive tensor rank in an orthonormal frame.
The family of original chords is distinct from the space of
chords on the enlarged manifold. -/
namespace OnePatch.Reduction
open Boundary Projection Geometry Filter Topology Set MeasureTheory Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {E Q G H V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
   {γ : Family E Q} {u : E × Vel E → ℝ} {j : ℕ}

/-- Local chart hypotheses are only required on the enlarged chords that
actually meet the set of irregular points. No claim of analyticity is
made for arbitrary velocities. -/
structure Extension (G H V W : Type) [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Sampler E j) (u : E × Vel E → ℝ) where
  K : Set E
  compact : IsCompact K
  outside : ∀ x ∉ K, ∀ v, u (x,v) = 0
  κ : E × Vel E → G
  cont : ContinuousOn κ (exceptional (remainder s u) j)
  atlas : ∀ p : G, Atlas.Patch G H p
  charts : ∀ p, ∀ q ∈ κ '' exceptional (remainder s u) j, (atlas p).block ∈ 𝓝 q →
    Nonempty (Lifts.Chart V W (remainder s u) j κ (atlas p) q)

section Global
variable [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E]

theorem polynomial {s : Sampler E j} (hn : 1 < Module.rank ℝ E)
    (r : Extension G H V W s u) : remainder s u = 0 := by
  letI := Fibre.connected hn
  have hk := (Ray.compact s r.compact r.outside).image_of_continuousOn r.cont
  have h₀ := Elimination.empty (B := E) (V := V) (W := W) r.atlas hk
    (fun p q hq hi => (r.charts p q hq hi).map (fun c => c.tube hq))
  have hreg (z) : Regular (Fibre.fields E E j) (remainder s u) z := by
    apply Classical.byContradiction
    intro h
    have ha := mem_image_of_mem r.κ (show z ∈ exceptional (remainder s u) j from h)
    rw [h₀] at ha
    exact ha
  refine normalized_zero Fibre.unique hreg s.proj ?_ (fun x => s.kill (fun v => u (x,v)))
  intro a ha x
  obtain ⟨b,hb⟩ := ha x
  have he : (fun v => a (x,v)) = traceMap E j b := funext hb
  rw [he]
  exact s.fixes b

/-- Zero ray integrals give a smooth coefficient field vanishing on
the boundary whose derivative along every lifted chord is the source. -/
theorem potential (hn : 1 < Module.rank ℝ E)
    (f : E → E [×(j+1)]→L[ℝ] ℝ)
    (hc : ∀ q, Continuous (fun t => eval f (γ.path q t)))
    (hp : Ray.Primitive γ (eval f) u) (hu : Continuous u)
    (hs : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E j, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Extension G H V W s u))
    (hz : ray γ (eval f) = 0) : Potential γ j (eval f) := by
  obtain ⟨s⟩ := sampler (E := E) j
  have hb := Ray.boundary hp hu hz
  obtain ⟨r⟩ := ext s hb
  have h := polynomial hn r
  let a : E → E [×j]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  have he : u = eval a := by
    funext z
    exact sub_eq_zero.mp (congrFun h z)
  refine ⟨a,contDiff_iff_contDiffAt.mpr (fun x => s.smooth (w := u)
    (fun v => (hs v).contDiffAt)),?_,?_⟩
  · intro x hx
    have h₀ : (fun i : s.points => u (x,i.val)) = 0 := funext (fun i => hb x hx i.val)
    exact (congrArg s.lift h₀).trans (map_zero _)
  · intro q t ht
    rw [← he]
    exact Ray.derivative hp hc q ht

end Global

end
end OnePatch.Reduction

