import RCellIncoming
import RCellPolynomial
import RCellTail
import RChartSymbol
import RChartReal

/-! Transfer of the marked equation to the scaled contour operator. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 270000



variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
open Laurent.Circle BoxFrame

theorem BoxFrame.transfer (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : BoxFrame.Transfer V := by
  intro k n T ρ r F P L W E e Γ B o hA _ _ g h
  let c := (1:ℝ)/20000000
  have hc : 0 < c := by unfold c; norm_num
  have hc' : c ≤ 1/200 := by unfold c; norm_num
  refine ⟨c,hc,le_rfl,RealEquation.complex ?_ g hc'⟩
  intro U hu _ he
  let H := exteriorValue L W
  have he' : ∀ᶠ y : Site V in 𝓝 0, ∀ θ, U (cellEmbed y) θ = H y (point (T/2) θ) := by
    have ht : Tendsto (cellEmbed (V := V)) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using cellEmbed.continuous.tendsto (0 : Site V)
    filter_upwards [ht.eventually he] with y hy
    intro θ
    rw [hy]
    simp [cellEmbed,continued,liftedSlope,H,exteriorValue]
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
  let s := cellForm E e (gamma E e hA i) i (Recenter.R i)⁻¹ 2
  let K := -Complex.I * ((Recenter.R i)⁻¹ : ℝ) * (depth a i.val : ℂ)
  obtain ⟨d,hd⟩ := quadratic_slope (B y.1) y.2
  refine g.exterior.cell_polynomial (s := s) (i := i) (x := x) hy hu he'' rfl
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl (fun _ => rfl) (fun _ => rfl) (N := 3) (c := fun n => K*d n) ?_
  filter_upwards [g.exterior.tail_projective hy h] with t ht
  have hh := symbol_real o hA i x t (H y t) (_root_.deriv (H y) (t:ℂ))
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
