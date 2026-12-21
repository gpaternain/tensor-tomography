import SPath
import RChartAcceleration

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

theorem frame_path [FiniteDimensional ℝ E] (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    {O : Set (Space Z × (ℝ × Z))}
    (reg : ∀ᶠ t in 𝓝 a, t ≠ a → normalize (T.forward C.χ (γ₀ t)) ∈ O) :
    ∃ γ : ℝ → Space Z × (ℝ × Z), γ 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt γ (field (T.coordinateAcceleration C.χ ∘ C.base) (γ t)) t) ∧
      (∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ O) := by
  have hz : T.forward C.χ p = (0,(0,1,0)) := by
    have e : T.forward C.χ p = (C.χ p.1,(C.v p).2.1,(C.v p).1,(C.v p).2.2) := by
      rw [h.frame]
      rfl
    rw [e,h.center,h.axis]
    rfl
  have ht : Tendsto γ₀ (𝓝 a) (𝓝 p) := by
    rw [← hp]
    exact vel.self_of_nhds.continuousAt
  have ht₁ : Tendsto (fun t => (γ₀ t).1) (𝓝 a) (𝓝 p.1) := continuousAt_fst.tendsto.comp ht
  have hm := T.smooth_matrix C.smooth.self_of_nhds hσ.self_of_nhds
  have hinv : ∀ᶠ x in 𝓝 p.1, (T.matrix C.χ x).IsInvertible :=
    (ContactChart.inverse_near (Z := Z) hm.continuousAt (T.matrix_invertible h)).2
  refine normalize_path (x := T.forward C.χ ∘ γ₀) (by rw [comp_apply,hp,hz]) ?_ reg
  filter_upwards [vel, ht₁.eventually C.smooth, ht₁.eventually hσ, ht.eventually C.inverse,
    ht₁.eventually hinv] with t hv hχ hs hi hm'
  obtain ⟨d,e⟩ := T.forward_derivative (z := γ₀ t) hχ hs
  have hd := d.hasFDerivAt.comp_hasDerivAt t hv
  rw [e] at hd
  change HasDerivAt _ ((T.forward C.χ (γ₀ t)).2,
    T.coordinateAcceleration C.χ (C.base (C.χ (γ₀ t).1))
      (T.matrix C.χ (γ₀ t).1 (c.θ (γ₀ t).2).val)
      (T.matrix C.χ (γ₀ t).1 (c.θ (γ₀ t).2).val)) t
  rw [hi.1,T.coordinateAcceleration_eval C.χ (γ₀ t).1 hm']
  exact hd

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
