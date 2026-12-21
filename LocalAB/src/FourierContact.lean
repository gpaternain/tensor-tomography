import UniformTaylor
import IncomingResult
import TranslatedTrace

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology MeasureTheory Boxes Metric
open scoped ContDiff BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {m p : ℕ} {α : Measure (Fin p → ℝ)} [IsProbabilityMeasure α]
    {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
    {F : Space V → ℝ × V → ℂ}

/-- A real-data version of the local criterion. The extension constructed
from the angular germ supplies both the series and the pointwise complex
continuation. A separate cell proof can use the resulting family at any
sufficiently large radius and any sufficiently small patch. -/
theorem marked_from_fourier {w : (Fin p → ℂ) → W}
    {u : (Fin m → ℝ) → (Fin p → ℝ) → ℂ} (hw : AnalyticAt ℂ w 0)
    (data : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c : Spectrum m p → ℂ, RealFourierData α w u t c)
    (A : Space V →L[ℝ] (Fin m → ℝ)) (B : (ℝ × V) →L[ℝ] (Fin p → ℝ))
    (hB : ‖B‖ ≤ 1) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (he : ∀ x ∈ ball 0 r, ∀ y ∈ ball 0 a, u (A x) (B y) = F x y)
    {Γ : Acceleration V} {Q : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}
    (hg : ∀ᶠ x in 𝓝 (0 : Space V), ContDiffAt ℝ ∞ Γ x)
    (ht : ∀ᶠ z in 𝓝 ((0 : Space V),((0,1,0) : Space V)),
      DifferentiableAt ℝ (coneLift F) z ∧
      fderiv ℝ (coneLift F) z (z.2,diagonalAcceleration Γ z.1 z.2) = Q z.1 z.2 z.2)
    (cell : ∀ (ρ : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
      (G : Space V × (Fin p → ℂ) → ℂ), 0 < ρ → ρ ≤ a →
      (∀ T : ℝ, 8 / ρ ≤ T → Extension T ρ (min r 1) F P (chartSlope B) G) →
      ∀ ε : ℝ, 0 < ε → ∃ (T : ℝ) (_hT : 8 / ρ ≤ T) (b : ℝ) (ht : 0 < T),
        0 < b ∧ b ≤ min (min r 1) ε ∧ CellProblem μ ν ht b P) :
    MarkedData μ ν F := by
  obtain ⟨ρ,P,G,hρ,hρ',g⟩ := uniform_extension hw data A B hB hr ha he
  refine ⟨?_,Γ,Q,hg,ht⟩
  intro ε hε
  obtain ⟨T,hT,b,_,hb,hb',hc⟩ := cell ρ P G hρ hρ' g ε hε
  have s := g T hT
  have hsub : b ≤ min r 1 := (le_min_iff.mp hb').1
  have small := hsub.trans s.small
  have e : Extension T ρ b F P (chartSlope B) G :=
    ⟨s.positive,s.margin,hb,small,s.norm,
      fun _ hx => s.series _ (ball_subset_ball hsub hx),
      fun _ hx => s.smooth _ (ball_subset_ball hsub hx),
      fun _ hx => s.holo _ (ball_subset_ball hsub hx),
      fun _ hx => s.agree _ (ball_subset_ball hsub hx)⟩
  exact ⟨T,ρ,b,P,p,chartSlope B,G,(le_min_iff.mp hb').2,e,hc⟩

end
end OnePatch.Physical.Geometry.Contour
