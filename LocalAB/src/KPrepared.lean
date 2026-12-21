import KCellTransfer
import KReal

/-! A single angular extension and the ordinary marked transport law
supply all ingredients for the continuation theorem. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter Metric Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} {r : ℝ}
    {F : Space V → ℝ × V → ℂ} {Γ : Acceleration V}
    {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ}

theorem TensorMarkedEquation.prepared
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    {n : ℕ} {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} (o : BoxFrame.Ortho E e)
    (h : TensorMarkedEquation k r F Γ B) (hr : 0 < r)
    (hA : ContDiff ℝ ∞ Γ) (hz : ∀ u v, (Γ 0 u v).2 = 0) {T ρ r₀ : ℝ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ} {n₀ : ℕ}
    {L : (ℝ × V) →L[ℝ] (Fin n₀ → ℂ)} {W : Space V × (Fin n₀ → ℂ) → ℂ}
    (g : Extension T ρ r₀ F P L W) :
    DegreePrepared k μ ν F := by
  intro ε hε
  let a := min ε (min r r₀)
  have ha : 0 < a := lt_min hε (lt_min hr g.patch)
  have hl : a ≤ min r r₀ := min_le_right _ _
  have ga := g.restrict_base ha (hl.trans (min_le_right _ _))
  have hm : TensorMarkedEquation k a F Γ B :=
    fun _ hx => h _ (ball_subset_ball (hl.trans (min_le_left _ _)) hx)
  obtain ⟨j,spray,speed,pde⟩ := hm.real_spray ha hA
  exact ⟨T,ρ,a,P,n₀,L,W,j,spray,min_le_left _ _,ga,speed,pde,
    ga.degree_cell_of_marked μ ν o hA hz hm⟩

end
end OnePatch.Physical.Geometry.Contour
