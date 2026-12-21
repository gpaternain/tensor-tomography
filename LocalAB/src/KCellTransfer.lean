import KCellSymbol
import KCellAssemble
import KTailPDE
import KMonomial

/-! The degree-k projective equation gives the full cell estimates. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 270000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k n l : ℕ}
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] (Fin l → ℂ)} {W : Space V × (Fin l → ℂ) → ℂ}
open Laurent.Circle BoxFrame

theorem Extension.degree_cell_of_marked
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
    (g : Extension T ρ r F P L W)
    {E : Fin n → V} {e : V →ₗ[ℝ] (Fin n → ℝ)} (o : BoxFrame.Ortho E e)
    {Γ : Acceleration V} (hA : ContDiff ℝ ∞ Γ) (hz : ∀ u v, (Γ 0 u v).2 = 0)
    {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ} (h : TensorMarkedEquation k r F Γ B) :
    DegreeCellProblem k μ ν g.positive r P := by
  let c := (1:ℝ)/20000000
  have hc : 0 < c := by unfold c; norm_num
  have hc' : c ≤ 1/200 := by unfold c; norm_num
  apply degree_problem μ ν k o hz g hc le_rfl (hA := hA)
  refine DegreeRealEquation.complex ?_ g hc'
  intro U hu _ he
  let H := degreeExteriorValue k L W
  have he' : ∀ᶠ y : Site V in 𝓝 0, ∀ θ, U (cellEmbed y) θ = H y (point (T/2) θ) := by
    have ht : Tendsto (cellEmbed (V := V)) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using cellEmbed.continuous.tendsto (0 : Site V)
    filter_upwards [ht.eventually he] with y hy
    intro θ
    rw [hy]
    simp [cellEmbed,degreeContinued,liftedSlope,H,degreeExteriorValue]
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp he'
  filter_upwards [choose_depth g.patch hb] with a ha
  intro i x hx
  let y := spatial (place a i.val x)
  have hx' : x ∈ Q V (6*(2*c)) := ball_subset_ball (by linarith : 8*c ≤ 6*(2*c)) hx
  have hy : y ∈ ball 0 r :=
    ball_subset_ball (by linarith [g.patch] : r/4 ≤ r) (placed_small ha.2.1
      (by linarith : 2*c ≤ 1/100) (by linarith [g.patch]) ha.2.2.1 i hx')
  have hy' : y ∈ ball 0 b := placed_small ha.2.1 (by linarith : 2*c ≤ 1/100) hb ha.2.2.2 i hx'
  have he'' : ∀ᶠ p in 𝓝 y, ∀ θ, U (cellEmbed p) θ = H p (point (T/2) θ) :=
    (isOpen_ball.eventually_mem hy').mono fun _ hp => hb' (mem_ball.mp hp)
  let s := cellForm E e (gamma E e hA i) i (Recenter.R i)⁻¹ ((k+1 : ℕ) : ℝ)
  let K := -Complex.I * ((Recenter.R i)⁻¹ : ℝ) * (depth a i.val : ℂ)
  obtain ⟨d,hd⟩ := tensor_slope (B y.1) y.2
  refine (g.degreeExterior k).cell_polynomial (s := s) (i := i) (x := x) hy hu he'' rfl
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) (fun _ => rfl) (N := k+1+1) (c := fun n => K*d n) ?_
  filter_upwards [(g.degreeExterior k).tail_projective hy h] with t ht
  have hh := degree_symbol_real k o hA i x t (H y t) (_root_.deriv (H y) (t:ℂ))
    (fderiv ℝ (fun p => H p t) y)
  refine hh.trans ?_
  change K * _ = _
  refine (congrArg (fun z => K*z) (ht.trans (hd t))).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end
end OnePatch.Physical.Geometry.Contour
