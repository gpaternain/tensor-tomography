import RChartLift
import RChartSubtract

/-! Real angular Fourier data for the original homogeneous lift suffice
for the corrected difference with every smooth local one-form. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric MeasureTheory OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 200000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E]
    {k m : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {α : Measure (Fin k → ℝ)} [IsProbabilityMeasure α]

theorem FrameTransport.extension_from_fourier (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hi : (T.g.σ p.1).IsInvertible)
    {f : (Fin k → ℂ) → W} {u : (Fin m → ℝ) → (Fin k → ℝ) → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ d : Spectrum m k → ℂ, RealFourierData α f u t d)
    (A : Space Z →L[ℝ] (Fin m → ℝ)) (B : (ℝ × Z) →L[ℝ] (Fin k → ℝ))
    (D : (Fin k → ℝ) →L[ℝ] (ℝ × Z)) (hD : ∀ y, D (B y) = y)
    (hB : ‖B‖ ≤ 1) {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 b, u (A x) (B y) = C.difference w 0 x y) :
    SingleExtension (C.difference w a) := by
  obtain ⟨ρ,P,G,hρ,_,g⟩ := uniform_extension hf data A B hB hr hb he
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
