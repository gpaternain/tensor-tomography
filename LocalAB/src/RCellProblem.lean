import RCellAssemble
import TraceAssembly

/-! Closing the parameter quantifiers of the cell construction. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] {T c M ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {J : (ℝ × V) →L[ℝ] H} {W' : Space V × H → ℂ}

theorem Extension.cell_problem (g : Extension T ρ r F P J W')
    (n : ℕ) (c M : ℝ) (hc : 0 < c) (hc' : c ≤ 1/20000000) (hM : 1 ≤ M) (hMT : 8*T ≤ M)
    (build : ∀ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U → HasCompactSupport U →
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued J W' (x,Laurent.Circle.point (T/2) θ)) →
      ∀ B D q σ₀ : ℝ, 0 < B → 1 ≤ D → 0 < q → q ≤ 1/100 → 0 < σ₀ →
      let δ := q*c^2/D
      Parameters c q (8*T) δ (514*T) B (graphShift (Fin n) (upperCost (Fin n) M)) →
      ∃ (a : ℝ) (E : Fin n → V),
        0 < a ∧ a ≤ 1/100 ∧ 2*a < (r/4)^2 ∧ (∀ l, ‖E l‖ ≤ 1) ∧
        PhysicalBoxes μ ν E U a c q δ T 2 M σ₀) :
    CellProblem μ ν g.positive r P := by
  obtain ⟨U,K,C₁,_,_,hu,hs,he,h⟩ := g.cell_construction (Fin n) M hc (by linarith)
  refine ⟨n,c,514*T,M,K,hc,hc',by linarith [g.positive],hM,hMT,?_⟩
  intro B D q σ₀ hB hD hq hq' hσ δ par
  obtain ⟨a,E,ha,ha',hsm,hE,boxes⟩ := build U hu hs he B D q σ₀ hB hD hq hq' hσ par
  have hδ : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by linarith : 0 < D),one_mul]
    exact (mul_le_one₀ par.qmax (sq_nonneg c) (pow_le_one₀ hc.le par.cmax)).trans hD
  have hw : δ*(8*T) ≤ c := by linarith only [par.width,mul_pos par.delta par.apos]
  exact ⟨a,K,C₁,K,E,ha,ha',hsm,h μ ν ha' hsm par.delta hδ hw hE boxes⟩

end
end OnePatch.Physical.Geometry.Contour
