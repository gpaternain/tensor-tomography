import ChangeChart

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes
open OnePatch.Geometry OnePatch.Elimination OnePatch.Boundary OnePatch.Projection OnePatch.Ray
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V W Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    (m : Measure (Site Z)) [m.IsAddHaarMeasure]


variable {G H : Type} [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   {w₀ : E × Vel E → ℝ} {κ₀ : E × Vel E → G} {p q : G} {c : Atlas.Patch G H p}

/-- Geometry on an enlarged chord, with an analytic preparation problem at
a one-sided contact. No crossing conclusion is required in this chart. -/
structure MarkedChart (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w₀ : E × Vel E → ℝ) (κ₀ : E × Vel E → G)
    {p : G} (c : Atlas.Patch G H p) (q : G) where
  a : ℝ
  b : ℝ
  w : E × V → ℝ
  P : Set (E × V → ℝ)
  ev : V → W →ₗ[ℝ] ℝ
  γ : ℝ → E × V
  η : ℝ → E × V
  ι : E × V → E × Vel E
  D : ℝ → (E × V) →L[ℝ] H
  cover : ∀ z ∈ exceptional w₀ 1, κ₀ z = q → ∃ t ∈ Icc a b, ι (γ t) = z
  equiv : ∀ t ∈ Icc a b, ∀ᶠ z in 𝓝 (γ t), Regular P w z ↔
    Regular (Fibre.fields E E 1) w₀ (ι z)
  enters : Regular P w (γ a)
  leaves : Regular P w (γ b)
  motion : ∀ t ∈ Ioo a b, TransportAt P w γ t
  lift : ∀ t ∈ Icc a b, HasDerivAt γ (η t) t
  chord : ∀ t ∈ Icc a b, κ₀ (ι (γ t)) = q
  smooth : ∀ t ∈ Ioo a b, ∀ᶠ x in 𝓝 (γ t), ContDiffAt ℝ ∞ (c.coord ∘ κ₀ ∘ ι) x
  cont : ∀ t ∈ Ioo a b, ContinuousAt (κ₀ ∘ ι) (γ t)
  diff : ∀ t ∈ Ioo a b, HasStrictFDerivAt (c.coord ∘ κ₀ ∘ ι) (D t) (γ t)
  sub : ∀ t ∈ Ioo a b, Function.Surjective (D t)
  dim : Module.finrank ℝ H = Module.finrank ℝ V + Module.finrank ℝ V
  variational : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, t ≠ u → Variation (D t) (D u) (u-t)
  sep : ∀ b : W, (∀ v, ev v b = 0) → b = 0
  pol : ∀ b : W, AnalyticOnNhd ℝ (fun v => ev v b) univ
  repr : ∀ f ∈ P, ∀ x, ∃ b, ∀ v, f (x,v) = ev v b
  angular : ∀ t ∈ Ioo a b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∃ A : Set V, IsPreconnected A ∧ IsOpen A ∧ (γ t).2 ∈ A ∧
        (∀ v ∈ A, ∀ᶠ y in 𝓝 (γ t).1, ContDiffAt ℝ ∞ (fun x => w (x,v)) y) ∧
        (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v)) A)
  member : ∀ f : E → W, ContDiff ℝ ∞ f → (fun x => ev x.2 (f x.1)) ∈ P
  prepare : ∀ t ∈ Ioo a b, (∀ᶠ u in 𝓝 t, u ≠ t → Regular P w (γ u)) →
      ∀ A : Set V, IsOpen A → (γ t).2 ∈ A →
      ∀ s : E → ℝ, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ s x) → s (γ t).1 = 0 →
      fderiv ℝ s (γ t).1 ≠ 0 → fderiv ℝ s (γ t).1 (η t).1 = 0 →
      ∀ a : E → W, (∀ᶠ x in 𝓝 (γ t).1, ContDiffAt ℝ ∞ a x) →
      (∀ᶠ x in 𝓝 (γ t).1, AnalyticOnNhd ℝ (fun v => w (x,v) - ev v (a x)) A) →
      (∀ᶠ x in 𝓝 (γ t).1, s x < 0 → ∀ v ∈ A, w (x,v) - ev v (a x) = 0) →
      Nonempty (Representation μ ν w ev (γ t) a)

def MarkedChart.liftChart (m : Measure (Site Z)) [m.IsAddHaarMeasure]
    [FiniteDimensional ℝ E] (r : MarkedChart μ ν V W w₀ κ₀ c q) :
    Lifts.Chart V W w₀ 1 κ₀ c q where
  a := r.a
  b := r.b
  w := r.w
  P := r.P
  ev := r.ev
  γ := r.γ
  η := r.η
  ι := r.ι
  D := r.D
  cover := r.cover
  equiv := r.equiv
  enters := r.enters
  leaves := r.leaves
  motion := r.motion
  lift := r.lift
  chord := r.chord
  smooth := r.smooth
  cont := r.cont
  diff := r.diff
  sub := r.sub
  dim := r.dim
  variational := r.variational
  sep := r.sep
  pol := r.pol
  repr := r.repr
  angular := r.angular
  cross := by
    intro t ht hi A ho hv s hs hz hn htan b hb han hzero
    obtain ⟨u⟩ := r.prepare t ht hi A ho hv s hs hz hn htan b hb han hzero
    exact regular_of_representation μ ν m r.member hb u

end
end OnePatch.Physical.Geometry.Contour
