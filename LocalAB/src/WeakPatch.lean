import InversePatch
namespace OnePatch.Physical.Geometry
open MeasureTheory Filter Set Topology Gaussian
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {O : Set E} (m : Measure E) [m.IsAddHaarMeasure] {T : ℝ}
    {ν : Measure ℝ} [SFinite ν] (d : Gaussian.Data (E →ᵇ ℂ) ν T)
    {k : ℕ} {f : E × ℝ → ℂ}

omit [FiniteDimensional ℝ E] [BorelSpace E] [SFinite ν] [MeasurableSpace E] in
theorem test_subtract (f g : E × ℝ → ℂ) (hf : Transport.Test (O ×ˢ univ) f)
    (hg : Transport.Test (O ×ˢ univ) g) : onTest d (f-g) = onTest d f - onTest d g := by
  funext p
  have int (f : E × ℝ → ℂ) (hf : Transport.Test (O ×ˢ univ) f) :
      Integrable (fun t => phase t p.2 * f (p.1,t)) := by
    have ht : Continuous (fun t => phase t p.2) := by unfold phase; fun_prop
    have u := slice_test hf p.1
    exact (ht.mul u.1.continuous).integrable_of_hasCompactSupport u.compact.mul_left
  simp only [onTest,Pi.sub_apply,test,mul_sub,integral_sub (int f hf) (int g hg),sub_mul]

omit [SFinite ν] [m.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem vanishes_left {s : E → ℝ} (hz : ∀ x ∈ O, s x < 0 → ∀ η, d.K η x = 0) :
    Transport.Vanishes (inverseTest m O d) ((O ×ˢ univ) ∩ {p | s p.1 < 0}) := by
  intro f hf
  unfold inverseTest
  apply integral_eq_zero_of_ae
  filter_upwards with x
  apply integral_eq_zero_of_ae
  filter_upwards with η
  change onTest d f (x,η) = 0
  unfold onTest
  by_cases h : x ∈ O ∧ s x < 0
  · simp only [hz _ h.1 h.2, mul_zero]
  · have he (t : ℝ) : f (x,t) = 0 := hf.zero (fun u => h ⟨u.1.1,u.2⟩)
    simp only [he,test,mul_zero,integral_zero,zero_mul]

variable (ht : 0 < T) (ho : m O < ⊤)
    (hw : Integrable (fun η => (Dyadic.weight k η * ‖baseNorm m O d η‖)^2))
include ht ho hw

omit [SFinite ν] in
theorem inverse_sub (f g : E × ℝ → ℂ) (hf : Transport.Test (O ×ˢ univ) f)
    (hg : Transport.Test (O ×ˢ univ) g) :
    inverseTest m O d (f-g) = inverseTest m O d f - inverseTest m O d g := by
  have hi := tested_int m d ht ho hw hf
  have hj := tested_int m d ht ho hw hg
  unfold inverseTest
  rw [test_subtract d f g hf hg, ← integral_sub hi.integral_prod_left hj.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
  exact integral_sub hx hy

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {X : E × ℝ → E × ℝ} {b : E × ℝ → ℂ} {s : E → ℝ} {p : E}

theorem continuation (hO : IsOpen O) (hp : p ∈ O)
    (hz : ∀ x ∈ O, s x < 0 → ∀ η, d.K η x = 0)
    (eqn : ∀ f, Transport.Test (O ×ˢ univ) f →
      inverseTest m O d (fun x => fderiv ℝ f x (X x) + b x * f x) = 0)
    (flow : ∀ t ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) X b (fun x => s x.1) (p,t))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ ∀ η, ∀ x ∈ U, d.K η x = 0 := by
  have he : Transport.TransportEquation (inverseTest m O d) (O ×ˢ univ) X b :=
    ⟨inverse_sub m d ht ho hw,eqn⟩
  obtain ⟨U,hU,hu,hv,van⟩ := Transport.tests_on_patch he (vanishes_left m d hz)
    hO hp (off_strip m d ht ho hw hO) flow
  exact ⟨U,hU,hu,hv,frequency_zero m d ht ho hw hv hU van⟩

end
end OnePatch.Physical.Geometry

