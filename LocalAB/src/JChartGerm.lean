import JChartSeries

/-! The affine frame correction preserves local extension. -/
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

theorem SingleExtension.of_chart_series {F : Space Z → ℝ × Z → ℂ}
    {u : X × (Fin k → ℝ) → ℂ} (hj : Joint u)
    {d : ℝ} {P : X → FormalMultilinearSeries ℝ (Fin k → ℝ) ℂ}
    (hd : 0 < d) (hs : ∀ x ∈ ball 0 d,
      HasFPowerSeriesOnBall (fun y => u (x,y)) (P x) 0 (ENNReal.ofReal d))
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x,B y) = F x y) :
    SingleExtension F := by
  obtain ⟨ρ,b,G,_,_,_,_,g⟩ := chart_extension hj hd hs A B hB hr ha he
  exact ⟨8/ρ,ρ,b,_,k,chartSlope B,G,g _ le_rfl⟩

theorem FrameTransport.extension_from_chart_series (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    {u : X × (Fin k → ℝ) → ℂ} (hj : Joint u)
    {d : ℝ} {P : X → FormalMultilinearSeries ℝ (Fin k → ℝ) ℂ}
    (hd : 0 < d) (hs : ∀ x ∈ ball 0 d,
      HasFPowerSeriesOnBall (fun y => u (x,y)) (P x) 0 (ENNReal.ofReal d))
    (A : Space Z →L[ℝ] X) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (D : (Fin k → ℝ) →L[ℝ] (ℝ × Z)) (hD : ∀ y, D (B y) = y)
    (hB : ‖B‖ ≤ 1) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, u (A x,B y) = C.difference w 0 x y) :
    SingleExtension (C.difference w a) := by
  obtain ⟨ρ,b',G,_,_,_,_,g⟩ := chart_extension hj hd hs A B hB hr hb he
  obtain ⟨L,hL,hg⟩ := T.affine_germ h a ha hσ hi
  let R : (Fin k → ℂ) →L[ℝ] (Fin k → ℝ) := ContinuousLinearMap.pi
    (fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j))
  have h₁ (y : ℝ × Z) : R (chartSlope B y) = B y := by
    funext j
    exact Complex.ofReal_re _
  have h₂ (y : ℝ × Z) : R (Complex.I • chartSlope B y) = 0 := by
    funext j
    change (Complex.I * (B y j : ℂ)).re = 0
    simp
  exact (g _ le_rfl).subtract_germ (D.comp R)
    (fun y => by rw [ContinuousLinearMap.comp_apply,h₁,hD])
    (fun y => by rw [ContinuousLinearMap.comp_apply,h₂,map_zero]) L hL hg

end
end OnePatch.Physical.Geometry.Contour

