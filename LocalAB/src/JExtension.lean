import JScale
import JCommonSeries

/-! From joint smoothness and slope holomorphy to the contour extension. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory OnePatch.Boundary OnePatch.RankTwo
open OnePatch.Midpoint
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 200000

variable {E V X Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E] {k : ℕ}

theorem SingleExtension.of_joint {F : Space Z → ℝ × Z → ℂ}
    {u : X × (Fin k → ℝ) → ℂ} (hj : Joint u)
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x,B y) = F x y) :
    SingleExtension F := by
  obtain ⟨d,P,hd,hs⟩ := common_series hj
  exact SingleExtension.of_chart_series hj hd hs A B hB hr ha he

/-- There is no norm restriction on the split slope chart. -/
theorem FrameTransport.extension_from_joint (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    {u : X × (Fin k → ℝ) → ℂ} (hj : Joint u)
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (D : (Fin k → ℝ) →L[ℝ] (ℝ × Z)) (hD : ∀ y, D (B y) = y)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, u (A x,B y) = C.difference w 0 x y) :
    SingleExtension (C.difference w a) := by
  obtain ⟨v,B',D',hv,hD',hB',he'⟩ := hj.normalize_chart A B D hD he
  obtain ⟨d,P,hd,hs⟩ := common_series hv
  exact T.extension_from_chart_series h a ha hσ hi hv hd hs A B' D' hD' hB' hr hb he'

end
end OnePatch.Physical.Geometry.Contour

