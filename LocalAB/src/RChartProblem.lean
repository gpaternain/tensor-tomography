import RChartBoxes
import RCellProblem

/-! Reduction of the entire cell construction to the pointwise scaled
PDE on the actual contour, with one fixed orthonormal basis. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} {c T m ρ r : ℝ}
    {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W : Space V × H → ℂ}

/-- A purely local statement. The continuation is only prescribed at
the original circle over some neighbourhood of zero. -/
def LocalEquation (E : Fin n → V) (e : V →ₗ[ℝ] (Fin n → ℝ)) (hA : ContDiff ℝ ∞ A)
    (J : (ℝ × V) →L[ℝ] H) (W : Space V × H → ℂ) (T m c : ℝ) : Prop :=
  ∀ U₀ : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U₀ → HasCompactSupport U₀ →
    (∀ᶠ x in nhds 0, ∀ θ, U₀ x θ = continued J W (x,Laurent.Circle.point (T/2) θ)) →
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), equation E e hA U₀ T m a c

variable [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

theorem problem (o : Ortho E e) (hz : ∀ u v, (A 0 u v).2 = 0)
    (g : Extension T ρ r F P J W)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (heq : LocalEquation E e hA J W T 2 c) :
    CellProblem μ ν g.positive r P := by
  obtain ⟨M₀,h⟩ := control E e hA hz
  let M := max M₀ (8*T)
  have b := h M (le_max_left _ _)
  have hM : 8*T ≤ M := le_max_right _ _
  apply g.cell_problem n c M hc hc' (by linarith only [b.big]) hM
  intro U₀ hu hs he B₀ D q σ₀ _ hD _ hq hσ₀ δ p
  have ho := heq U₀ hu hs ((eventually_mem_set.mpr (ball_mem_nhds _
    (half_pos g.patch))).mono fun x hx => he x hx)
  have hd : δ ≤ 1 := delta_small hc p.cmax hq hD
  obtain ⟨a,ha,ha',hsm,boxes⟩ := (b.boxes_small μ ν o (by linarith only [hc']) hM
    p hd hq hσ₀ g.patch ho).exists
  exact ⟨a,E,ha,ha',hsm,o.unit,boxes⟩

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
