import RChartUnique
import RChartCoeffCR
import RChartPrepared

/-! Sufficient to derive the pointwise rescaled operator identity at
real transverse slopes, with a fixed buffer around the smaller box. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter Topology Recenter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ} {c T m ρ r : ℝ}
    {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} {A : Acceleration V}
    {hA : ContDiff ℝ ∞ A}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W : Space V × H → ℂ}

def RealEquation (E : Fin n → V) (e : V →ₗ[ℝ] (Fin n → ℝ)) (hA : ContDiff ℝ ∞ A)
    (J : (ℝ × V) →L[ℝ] H) (W : Space V × H → ℂ) (T m c : ℝ) : Prop :=
  ∀ U₀ : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U₀ → HasCompactSupport U₀ →
    (∀ᶠ x in nhds 0, ∀ θ, U₀ x θ = continued J W (x,Laurent.Circle.point (T/2) θ)) →
    ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ (i : Recenter.Index V a) (x : Coord V),
      x ∈ Q V (8*c) → cellOperator (cellForm E e (gamma E e hA i) i (Recenter.R i)⁻¹ m)
        (Recenter.R i)⁻¹ (unbuffered T U₀ i) (x,0) = 0

theorem RealEquation.complex (h : RealEquation E e hA J W T m c)
    (g : Extension T ρ r F P J W) (hc : c ≤ 1/200) :
    LocalEquation E e hA J W T m c := by
  intro U₀ hu hs he
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he
  let r' := min b r
  have hr : 0 < r' := lt_min hb g.patch
  have hl : r' ≤ r := min_le_right _ _
  have g' : Extension T ρ r' F P J W :=
    ⟨g.positive,g.margin,hr,hl.trans g.small,g.norm,
      fun _ hx => g.series _ (ball_subset_ball hl hx),
      fun _ hx => g.smooth _ (ball_subset_ball hl hx),
      fun _ hx => g.holo _ (ball_subset_ball hl hx),
      fun _ hx => g.agree _ (ball_subset_ball hl hx)⟩
  have he' : ∀ x ∈ ball 0 (r'/2), ∀ θ, U₀ x θ = continued J W (x,Laurent.Circle.point (T/2) θ) :=
    fun _ hx => hb' ((mem_ball.mp hx).trans_le ((half_lt_self hr).le.trans (min_le_left _ _)))
  have hU := (g'.affine_analytic hu he').1
  filter_upwards [h U₀ hu hs he,choose_depth hr one_pos] with a ha hsm
  intro i x hx
  have hcr : CR (omega V c c 8) (unbuffered T U₀ i) := by
    have hd := unbuffered_smooth g.positive hu i
    exact ⟨hd,fun p hp u => jet_line_cr hU g.positive i hsm.2.1 hc hr hsm.2.2.1 hp
      (hd.differentiable (by simp) p) Filter.EventuallyEq.rfl u⟩
  exact (cr_operator (E := E) (e := e) hcr (omega_open _ _ _ _) hA i
    (Recenter.R i)⁻¹ m).unique (ha i) hx

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
