import ABPositive
import ABScalarReduction

/-! The scalar cases of the local theorems. The square uses the *same*
angular ball, so no choice of a smaller patch can discard the directions
witnessing one-sided regularity. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6500

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

theorem AngularBall.sq {u : X × (Fin n → ℝ) → ℝ} {p : X × (Fin n → ℝ)} {r : ℝ}
    (h : AngularBall u p r) : AngularBall (fun z => u z ^ 2) p r := by
  obtain ⟨hr,W,hW⟩ := h
  refine ⟨hr,fun z => W z ^ 2,?_⟩
  filter_upwards [hW] with x hx
  refine ⟨fun w hw => ⟨(hx.1 w hw).1.pow 2,(hx.1 w hw).2.pow 2⟩,?_⟩
  intro v hv
  rw [hx.2 v hv,Complex.ofReal_pow]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ} {f : E → ℝ}

/-- Theorem A, scalar source. -/
theorem FrameTransport.theoremA_scalar (T : FrameTransport c 0)
    (dim : 2 ≤ Module.finrank ℝ E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = f z.1)
    (hw : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ u z)
    {γ₀ : ℝ → E × (Fin n → ℝ)} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → ∀ᶠ z in 𝓝 (γ₀ t), u z = 0) :
    ∃ r, AngularBall u p r := by
  refine T.theoremA (k := 1) (f := pureTrace f) dim hσ hΓ hi hc
    (T.scalar_as_two hu) hw hp vel ?_
  exact his.mono fun _ h ht => c.regular_of_zero 1 (h ht)

/-- Theorem B, scalar source. First obtain a local one-form for u, then
a base function for its square. A linear form with constant square on
an open set of the unit sphere vanishes in dimension at least two. -/
theorem FrameTransport.theoremB_scalar (T : FrameTransport c 0)
    (dim : 2 ≤ Module.finrank ℝ E)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hc : AnalyticAt ℝ c.radial (c.θ p.2).val)
    (hu : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ u z ∧ fderiv ℝ u z (T.X z) = f z.1)
    {r : ℝ} (he : AngularBall u p r)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, ∀ᶠ z in 𝓝 (x,v), u z = 0)
    (hs : ∀ᶠ y in 𝓝 p.1, ContDiffAt ℝ ∞ s y)
    (hs0 : s p.1 = 0) (hsd : fderiv ℝ s p.1 ≠ 0)
    (ht : fderiv ℝ s p.1 (T.X p).1 = 0) :
    ∀ᶠ z in 𝓝 p, u z = 0 := by
  have hlin : Regular (c.tensorFields 1) u p := by
    refine T.theoremB (k := 1) (f := pureTrace f) dim hσ hΓ hi hc
      (T.scalar_as_two hu) he ?_ hs hs0 hsd ht
    filter_upwards [side] with x hx
    intro hneg
    obtain ⟨v,hv,h0⟩ := hx hneg
    exact ⟨v,hv,c.regular_of_zero 1 h0⟩
  obtain ⟨b,hb⟩ := T.scalar_square_as_one hu hlin
  refine scalar_zero_of_regular_pair dim hlin ?_
  refine T.theoremB (k := 0) (f := b) dim hσ hΓ hi hc hb he.sq ?_ hs hs0 hsd ht
  filter_upwards [side] with x hx
  intro hneg
  obtain ⟨v,hv,h0⟩ := hx hneg
  refine ⟨v,hv,c.regular_of_zero 0 ?_⟩
  filter_upwards [h0] with z hz
  exact sq_eq_zero_iff.mpr hz

#print axioms FrameTransport.theoremA_scalar
#print axioms FrameTransport.theoremB_scalar
end
end OnePatch.Physical.Geometry.Contour
