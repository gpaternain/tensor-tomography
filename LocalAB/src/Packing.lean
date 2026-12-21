import BoxCover
import RealDensity
import HaarCompare

namespace OnePatch.Physical.Geometry
open Set MeasureTheory Metric Boxes Recenter
noncomputable section
set_option maxHeartbeats 1600000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i p x : Coord V} {a c : ℝ}

/-- The constant is independent of all scales and input functions. -/
def Packing (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] (B : ℝ) : Prop :=
    ∀ (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (s : Signals V)
      {a c δ κ N : ℝ} {i : Coord V}, a ≤ 1/100 → 0 < c → c ≤ 1/100 →
      Admissible a i → 10 ≤ i.2.2.2.2 →
      IntegrableOn (s.density a δ κ i) (Q V (6*c)) μ →
      (∀ j : Coord V, Admissible a j →
        IntegrableOn (s.density a δ κ j) (Q V (c/100)) μ ∧
        (∫ x in Q V (c/100), s.density a δ κ j x ∂μ) ≤ N^2) →
      (∫ x in Q V (6*c), s.density a δ κ i x ∂μ) ≤ (B*N)^2

theorem recentered_bound (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    ∃ B : ℝ, 0 < B ∧ Packing V B := by
  obtain ⟨n,h⟩ := recenter_mass_uniform V
  let D := (8:ℝ)^Module.finrank ℝ (Coord V)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨Real.sqrt (1 + n * (64*D)),by positivity,?_⟩
  intro μ _ s a c δ κ N i ha hc hc' hi hr hI hg
  let f := s.density a δ κ
  let P := fun x => 0 ≤ (place a i x).1
  have cap := h c hc μ P (f i) (64*(D*N^2)) (by positivity)
    hI (fun _ _ => s.nonneg _ _) (fun _ _ hn => s.vanish _ _ hn)
  refine le_trans (cap ?_) ?_
  · intro p hp hp'
    have ready : Ready a i p c := ⟨ha,hc',hi,hr,hp⟩
    obtain ⟨hint,hle⟩ := hg _ (ready.new hp')
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hd)
      (by norm_num : (0:ℝ) ≤ 64))
    exact affine_integral μ (Recenter.T a i p) p (centre V) ready.backward (by norm_num)
      (measurableSet_ball.inter measurableSet_ball) (hI.mono_set inter_subset_left)
      hint (fun _ => s.nonneg _ _) (fun _ hx => ready.core hx.2)
      (fun x _ => s.compare _ _ ready x)
  · rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg N]

end
end OnePatch.Physical.Geometry

