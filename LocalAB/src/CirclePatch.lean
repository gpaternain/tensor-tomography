import CircleEquation
import CircleFlip
import CircleZeros
import FromSpray

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Frequency Topology MeasureTheory Set Filter
open scoped BoundedContinuousFunction ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 140000

variable {E V Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℝ} {l : ℕ} {O : Set (E × V)} {p : E}
    {F : E → ℝ × V → ℂ} {P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {U W : E × V → ℝ →ᵇ ℂ} {t : E × V → ℝ}
    {J : Type*} [Fintype J] {spray : J → Monomial (E × V)}

structure Trace (ht : 0 < T) (l : ℕ) (O : Set (E × V)) (F : E → ℝ × V → ℂ)
    (P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ) (U : E × V → ℝ →ᵇ ℂ) : Prop where
  smooth : ContDiff ℝ ∞ U
  compact : HasCompactSupport U
  real : ∀ w ∈ O, ∀ᶠ z in 𝓝 0, conj (F w.1 z) = F w.1 z
  series : ∀ w ∈ O, HasFPowerSeriesAt (F w.1) (P w.1) 0
  radius : ∀ w ∈ O, T⁻¹ • ((1,w.2) : ℝ × V) ∈ EMetric.ball 0 (P w.1).radius
  values : ∀ w ∈ O, U w = boundary ht l (P w.1) w.2

variable {ht : 0 < T}

theorem Trace.recover (r : Trace ht l O F P U) {A : Set (E × V)}
    (ha : IsOpen A) (hp : (p,0) ∈ A) (sub : A ⊆ O)
    (hz : ∀ η, ∀ x ∈ A, integral T (U x) η = 0) :
    ∀ᶠ y in 𝓝 p, ∀ n ≥ l, ∀ z, term (P y) n z = 0 := by
  obtain ⟨B,hB,C,hC,hle⟩ := mem_nhds_prod_iff.mp (ha.mem_nhds hp)
  filter_upwards [hB] with y hy
  intro n hn
  apply slice_zero
  filter_upwards [hC] with b hb
  have hx : (y,b) ∈ A := hle ⟨hy,hb⟩
  exact kill_terms ht (P := P y) (b := b) (r.radius (y,b) (sub hx))
    (fun η => (congrArg (fun f => integral T f η) (r.values (y,b) (sub hx))).symm.trans
      (hz η (y,b) hx)) n hn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure (E × V)) [m.IsAddHaarMeasure]

def mass (O : Set (E × V)) (T : ℝ) (U : E × V → ℝ →ᵇ ℂ) (η : ℝ) :=
  ∫ x in O, ‖integral T (U x) η‖ ∂m

omit [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem Trace.even (r : Trace ht l O F P U) (ho : IsOpen O) (η : ℝ) :
    ‖mass m O T U (-η)‖ = ‖mass m O T U η‖ := by
  apply congrArg norm
  apply setIntegral_congr_fun ho.measurableSet
  intro w hw
  have he := circle_reality (r.series w hw) ht l (r.radius w hw)
      Complex.conjLIE.toLinearIsometry (fun z x => map_mul conj z x) (r.real w hw) η
  rw [circleData_K,circleData_K] at he
  dsimp only
  rw [r.values w hw]
  exact he

omit [FiniteDimensional ℝ E] [m.IsAddHaarMeasure] in
theorem Trace.mass_cont (r : Trace ht l O F P U) (ho : m O < ⊤) :
    Continuous (mass m O T U) := by
  obtain ⟨d,hd⟩ := realize ht U r.smooth.continuous r.compact
  have h : baseNorm m O d = mass m O T U := by
    funext η
    simp only [baseNorm,mass,hd]
  rw [← h]
  exact baseNorm_cont m d ht ho

theorem polynomial_of_weight (spray : J → Monomial (E × V)) (r : Trace ht l O F P U)
    (ho : m O < ⊤) (hO : IsOpen O) (hp : (p,0) ∈ O)
    (hs : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2))
    (hz : ∀ x ∈ O, t x < 0 → ∀ᶠ z in 𝓝 0, F x.1 z = 0)
    (hw : ∀ x ∈ O, ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ)
    (eqn : Equation spray T O U W)
    (flow : ∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) (field spray) (adjoint spray) (fun x => t x.1) ((p,0),z)))
    {k : ℕ} (hg : Integrable (fun η => (Dyadic.weight k η * ‖mass m O T U η‖)^2)) :
    ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
      Laurent.extend l (F w.1) y z =
        ∑ n ∈ Finset.range l, y^(l-1-n) • term (P w.1) n z := by
  obtain ⟨d,hd⟩ := realize ht U r.smooth.continuous r.compact
  have hm : baseNorm m O d = mass m O T U := by
    funext η
    simp only [baseNorm,mass,hd]
  rw [← hm] at hg
  have he : ∀ x ∈ O, U x (2*Real.pi) = U x 0 := by
    intro x hx
    rw [r.values x hx]
    exact boundary_endpoints ht l (r.radius x hx)
  obtain ⟨smooth,strong⟩ := frequency_equation (u := fun w => d.K w.2 w.1)
    ht spray (fun x η => hd η x) r.smooth he hw eqn
  have zero : ∀ x ∈ O, t x < 0 → ∀ η, d.K η x = 0 := by
    intro x hx h η
    rw [hd,r.values x hx]
    exact integral_zero ht l x.2 (r.series x hx) (hz x hx h) η
  have heq := strong_to_weak spray m d ht ho hg hO smooth strong
  obtain ⟨A,hA,ha,sub,hk⟩ := continuation m d ht ho hg hO hp zero heq.equation flow
  simp_rw [hd] at hk
  exact common_cone (r.recover hA ha sub hk) hs

end
end OnePatch.Physical.Geometry.Contour
