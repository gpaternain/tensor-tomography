import RealWeight
import CoreBoxes

/-! Growth of the real tuple on a rescaled core. The three signal
components are already squared. The same constant works for every
admissible centre, dyadic level and width in the unit interval. -/
namespace OnePatch.Physical.Geometry
open Set MeasureTheory Metric Boxes Recenter
noncomputable section
set_option maxHeartbeats 1400000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Signals V} {a c H T δ : ℝ}

structure CoreGrowth (s : Signals V) (a c H T : ℝ) : Prop where
  value : ∀ i : Index V a, ContinuousOn s.value (place a i.val '' closedQ V (c/100))
  dy : ∀ i : Index V a, ContinuousOn s.dy (place a i.val '' closedQ V (c/100))
  dz : ∀ i : Index V a, ContinuousOn s.dz (place a i.val '' closedQ V (c/100))
  bound : ∀ i : Index V a, ∀ x ∈ Q V (c/100),
    let y := place a i.val x
    let K := H^2 * Real.exp (4*T*R i)
    s.value y ≤ K ∧ s.dy y ≤ K ∧ s.dz y ≤ K

namespace CoreGrowth
variable (p : CoreGrowth s a c H T)
include p

theorem cont (δ : ℝ) (i : Index V a) :
    ContinuousOn (s.energy a δ i.val) (closedQ V (c/100)) := by
  have h := (place_continuous a i.val).continuousOn (s := closedQ V (c/100))
  have v := (p.value i).comp h (mapsTo_image _ _)
  have y := (p.dy i).comp h (mapsTo_image _ _)
  have z := (p.dz i).comp h (mapsTo_image _ _)
  exact (v.add (continuousOn_const.mul y)).add (continuousOn_const.mul z)

theorem pointwise (ha : a ≤ 1/100) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (i : Index V a) (x) (hx : x ∈ Q V (c/100)) :
    s.energy a δ i.val x ≤ 3 * (H^2 * Real.exp (4*T*R i)) := by
  have hr : 1 ≤ i.val.2.2.2.2 := (by norm_num : (1:ℝ) ≤ 4).trans i.property.freq
  have hp := i.property.pos.le
  have hu := (small_centre ha i.property).1
  have hf := zero_lt_one.trans_le hr
  have h₁ : (depth a i.val / i.val.2.2.2.2)^2 ≤ 1 :=
    pow_le_one₀ (div_nonneg hp hf.le) ((div_le_one hf).mpr (hu.trans hr))
  have h₂ : δ^2 * (depth a i.val ^ 2 / i.val.2.2.2.2)^2 ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hd hd')
      (sq_nonneg _) (pow_le_one₀ (div_nonneg (sq_nonneg _) hf.le)
        ((div_le_one hf).mpr ((pow_le_one₀ hp hu).trans hr)))
  obtain ⟨hv,hy,hz⟩ := p.bound i x hx
  obtain ⟨_,hy',hz'⟩ := s.pos (place a i.val x)
  dsimp only [Signals.energy]
  linarith only [hv,hy,hz,mul_le_of_le_one_left hy' h₁,mul_le_of_le_one_left hz' h₂]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]

theorem integrable (δ : ℝ) (i : Index V a) :
    IntegrableOn (s.energy a δ i.val) (Q V (c/100)) μ :=
  ((p.cont δ i).integrableOn_compact (compact_Q _)).mono_set ball_subset_closedBall

theorem growth (ha : a ≤ 1/100) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (i : Index V a) :
    Real.sqrt (∫ x in Q V (c/100), s.energy a δ i.val x ∂μ) ≤
      Real.sqrt (μ.real (Q V (c/100)) * (3*H^2)) * Real.exp (2*T*R i) := by
  have he := setIntegral_mono_on (p.integrable μ δ i)
    (integrableOn_const.mpr (Or.inr measure_ball_lt_top))
    measurableSet_ball (p.pointwise ha hd hd' i)
  rw [setIntegral_const,smul_eq_mul] at he
  apply (Real.sqrt_le_sqrt he).trans_eq
  rw [show 4*T*R i = 2*T*R i + 2*T*R i by ring, Real.exp_add]
  rw [show μ.real (Q V (c/100)) * (3*(H^2 * (Real.exp (2*T*R i) * Real.exp (2*T*R i)))) =
      (μ.real (Q V (c/100)) * (3*H^2)) * Real.exp (2*T*R i)^2 by ring]
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (Real.exp_pos _).le]

theorem inputs (ha : a ≤ 1/100) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
      (∀ i : Index V a, IntegrableOn (s.energy a δ i.val) (Q V (c/100)) μ) ∧
      (∀ i : Index V a,
        Real.sqrt (∫ x in Q V (c/100), s.energy a δ i.val x ∂μ) ≤ C * Real.exp (2*T*R i)) := by
  refine ⟨max 1 (Real.sqrt (μ.real (Q V (c/100)) * (3*H^2))),le_max_left _ _,?_⟩
  intro δ hd hd'
  exact ⟨p.integrable μ δ,fun i => (p.growth μ ha hd hd' i).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩

end CoreGrowth
end
end OnePatch.Physical.Geometry
