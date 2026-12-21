import RChartProblem
import RChartCone
import RChartBasis

/-! One fixed extension and one scaled equation suffice for Prepared.
All radii, directions, coordinate bounds and the marked transport
equation are obtained with the same smooth acceleration. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter Topology Metric OnePatch.Boundary OnePatch.RankTwo
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 220000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure (Coord Z)) [μ.IsAddHaarMeasure] (ν : Measure Z) [ν.IsAddHaarMeasure]
    {k n : ℕ} {T₀ ρ r b : ℝ}
    {P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ}
    {L : (ℝ × Z) →L[ℝ] (Fin k → ℂ)} {W : Space Z × (Fin k → ℂ) → ℂ}
    {F : Space Z → ℝ × Z → ℂ} {A : Acceleration Z}

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem Extension.restrict_base (g : Extension T₀ ρ r F P L W) {r' : ℝ}
    (hr : 0 < r') (hl : r' ≤ r) : Extension T₀ ρ r' F P L W :=
  ⟨g.positive,g.margin,hr,hl.trans g.small,g.norm,
    fun _ hx => g.series _ (ball_subset_ball hl hx),
    fun _ hx => g.smooth _ (ball_subset_ball hl hx),
    fun _ hx => g.holo _ (ball_subset_ball hl hx),
    fun _ hx => g.agree _ (ball_subset_ball hl hx)⟩

theorem FrameTransport.prepared_scaled (T : FrameTransport c w)
    (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hA : T.Realized C A)
    (g : Extension T₀ ρ r (C.difference w a) P L W)
    {D : Fin n → Z} {e : Z →ₗ[ℝ] (Fin n → ℝ)} (o : BoxFrame.Ortho D e)
    (hb : 0 < b) (hb' : b ≤ 1/20000000)
    (eq : BoxFrame.LocalEquation D e hA.smooth L W T₀ 2 b) :
    Prepared μ ν (C.difference w a) := by
  obtain ⟨B,r₀,hr₀,hr,he⟩ := T.realized_cone h a ha hσ hA g
  intro ε hε
  let r' := min ε r₀
  have hp : 0 < r' := lt_min hε hr₀
  have gr := g.restrict_base hp ((min_le_right _ _).trans hr)
  have hm : MarkedEquation r' (C.difference w a) A B :=
    fun x hx => he x (ball_subset_ball (min_le_right _ _) hx)
  obtain ⟨j,spray,speed,pde⟩ := cone_spray isOpen_ball (mem_ball_self hp) hA.smooth hm.cone
  exact ⟨T₀,ρ,r',P,k,L,W,j,spray,min_le_left _ _,gr,speed,pde,
    BoxFrame.problem μ ν o hA.zero gr hb hb' eq⟩

end
end OnePatch.Physical.Geometry.Contour
