import CirclePatch

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Topology Metric Laurent.Circle
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a δ c T R H : ℝ} {s : Signals V}

abbrev Space (V : Type*) := ℝ × ℝ × V

def join (x : Space V × V) (z : ℝ) : Coord V :=
  (x.1.1,x.1.2.1,x.1.2.2,x.2,z)

def spatial (x : Coord V) : Space V × V := ((x.1,x.2.1,x.2.2.1),x.2.2.2.1)

def originBox (V : Type*) [NormedAddCommGroup V] (ha : 0 < a) (hr : 4 ≤ R) : Index V a := by
  refine ⟨(0,0,0,0,R),?_,?_,hr⟩
  · simpa [depth] using ha
  · simp only [depth,norm_zero,sq,zero_mul,sub_zero]
    linarith

theorem origin_depth (V : Type*) [NormedAddCommGroup V] (ha : 0 < a) (hr : 4 ≤ R) :
    depth a (originBox V ha hr).val = a := by
  simp [originBox,depth]

theorem origin_control (V : Type*) [NormedAddCommGroup V] (ha : 0 < a)
    {r u : ℝ} (hr : 4 ≤ r*u) (hu : u ∈ Icc (1:ℝ) 2) :
    L 0 (originBox V ha hr) ≤ (4 / a^4) * r^2 := by
  rw [L,pow_zero,one_mul,origin_depth]
  change (r*u)^2/a^4 ≤ _
  rw [div_mul_eq_mul_div,mul_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by nlinarith [hu.1,hu.2]) (sq_nonneg r)

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {U : Space V × V → ℝ →ᵇ ℂ} {O : Set (Space V × V)}

def density (T : ℝ) (U : Space V × V → ℝ →ᵇ ℂ) (w : Coord V) : ℝ :=
  ‖integral T (U (spatial w)) w.2.2.2.2‖^2

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem density_cont (ht : 0 < T) (hU : ContDiff ℝ ∞ U) :
    Continuous (density T U) := by
  have he : Continuous (fun w : Coord V => (spatial w,w.2.2.2.2)) := by
    unfold spatial
    fun_prop
  exact (((smooth_transform ht hU).continuous.comp he).norm.pow 2)

variable (μ : Measure (Coord V)) [μ.IsAddHaarMeasure]
    (m : Measure (Space V × V)) [m.IsAddHaarMeasure]

def Dominates (s : Signals V) (a c T : ℝ) (U : Space V × V → ℝ →ᵇ ℂ) : Prop :=
  ∀ R : ℝ, 4 ≤ R → ∀ x ∈ Q V (c/100),
    let w := place a (0,0,0,0,R) x
    density T U w ≤ s.value w

theorem compare_energy (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (g : CoreGrowth s a c H T)
    (hv : Dominates s a c T U) (ha : 0 < a) (hr : 4 ≤ R) (δ : ℝ) :
    (∫ x in Q V (c/100), density T U (place a (0,0,0,0,R) x) ∂μ) ≤
      ∫ x in Q V (c/100), s.energy a δ (originBox V ha hr).val x ∂μ := by
  let i := originBox V ha hr
  have hi := ((density_cont ht hU).comp (place_continuous a i.val)).continuousOn.integrableOn_compact (μ := μ)
    (compact_Q (V := V) (c/100))
  refine setIntegral_mono_on (hi.mono_set ball_subset_closedBall)
    (g.integrable μ δ i) measurableSet_ball ?_
  intro x hx
  apply (hv R hr x hx).trans
  change s.value (place a i.val x) ≤ s.energy a δ i.val x
  obtain ⟨_,hy,hz⟩ := s.pos (place a i.val x)
  unfold Signals.energy
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hy)).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hz))

omit [m.IsAddHaarMeasure] in
theorem mass_squared (ht : 0 < T) (hU : ContDiff ℝ ∞ U) (hs : HasCompactSupport U)
    (ho : m O < ⊤) (η : ℝ) :
    ‖mass m O T U η‖^2 ≤ m.real O * ∫ x in O, density T U (join x η) ∂m := by
  obtain ⟨d,hd⟩ := realize ht U hU.continuous hs
  have hb := baseNorm_sq m d ho η
  simp only [baseNorm,hd] at hb
  rw [Real.norm_eq_abs,sq_abs]
  exact hb

end
end OnePatch.Physical.Geometry.Contour
