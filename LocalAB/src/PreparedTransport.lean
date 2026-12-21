import NormalizedChart
import MarkedTransport

/-! The rank-two local construction needs the actual homogeneous real
transport equation only as a germ at the marked direction. All spray
and speed data are then generated for the chosen contour. -/
namespace OnePatch.Physical.Geometry.Contour
open MeasureTheory Boxes Metric Topology Filter
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
  {F : Space V → ℝ × V → ℂ}

/-- Includes no real spray hypotheses. -/
def ExtensionCells (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (F : Space V → ℝ × V → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (T ρ r : ℝ) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (k : ℕ) (L : (ℝ × V) →L[ℝ] (Fin k → ℂ)) (W : Space V × (Fin k → ℂ) → ℂ),
    r ≤ ε ∧ ∃ g : Extension T ρ r F P L W, CellProblem μ ν g.positive r P

theorem Prepared.of_marked {Γ : Acceleration V}
    {B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}
    (hg : ∀ᶠ x in 𝓝 (0 : Space V), ContDiffAt ℝ ∞ Γ x)
    (ht : ∀ᶠ p in 𝓝 ((0 : Space V),((0,1,0) : Space V)),
      DifferentiableAt ℝ (coneLift F) p ∧
      fderiv ℝ (coneLift F) p (p.2,diagonalAcceleration Γ p.1 p.2) = B p.1 p.2 p.2)
    (cells : ExtensionCells μ ν F) : Prepared μ ν F := by
  obtain ⟨A,ha,he⟩ := smooth_germ hg
  obtain ⟨U,hU,D,hD,h⟩ := mem_nhds_prod_iff.mp ht
  obtain ⟨r₀,hr₀,sub⟩ := Metric.eventually_nhds_iff.mp ((eventually_mem_set.mpr hU).and he)
  intro ε hε
  obtain ⟨T,ρ,r,P,k,L,W,hr,g,cell⟩ := cells (min ε r₀) (lt_min hε hr₀)
  have hm : MarkedEquation r F A B := by
    intro x hx
    obtain ⟨hx',e⟩ := sub ((mem_ball.mp hx).trans_le (le_min_iff.mp hr).2)
    filter_upwards [hD] with v hv
    have ht' := h (show (x,v) ∈ U ×ˢ D from ⟨hx',hv⟩)
    change Γ x = A x at e
    simp only [Set.mem_setOf_eq,diagonalAcceleration,e] at ht' ⊢
    exact ht'
  obtain ⟨j,spray,speed,pde⟩ :=
    cone_spray isOpen_ball (mem_ball_self g.patch) ha hm.cone
  exact ⟨T,ρ,r,P,k,L,W,j,spray,(le_min_iff.mp hr).1,g,speed,pde,cell⟩

end
end OnePatch.Physical.Geometry.Contour
