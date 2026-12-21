import TraceSignals
import FromCircle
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

variable {ht : 0 < T}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : Measure (E × V)) [m.IsAddHaarMeasure]

theorem polynomial_of_trace (spray : J → Monomial (E × V)) (r : Trace ht l O F P U)
    (ho : m O < ⊤) (hO : IsOpen O) (hp : (p,0) ∈ O)
    (hs : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2))
    (hz : ∀ x ∈ O, t x < 0 → U x = 0)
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
    rw [hd,hz x hx h,← transform_apply ht,map_zero]
  have heq := strong_to_weak spray m d ht ho hg hO smooth strong
  obtain ⟨A,hA,ha,sub,hk⟩ := continuation m d ht ho hg hO hp zero heq.equation flow
  simp_rw [hd] at hk
  exact common_cone (r.recover hA ha sub hk) hs

end
end OnePatch.Physical.Geometry.Contour

