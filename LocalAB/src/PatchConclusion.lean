import WeakPatch
import CoreSupport

namespace OnePatch.Physical.Geometry
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


variable {a C K C₁ K₁ K₂ rank M σ₀ τ η : ℝ} {s : Signals V}

open scoped BoundedContinuousFunction
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {H : ℝ} {O : Set E} {p : E} {b : E × ℝ → ℂ} {X : E × ℝ → E × ℝ} {t : E → ℝ}
  {ν₀ : Measure ℝ} [SFinite ν₀]
  (m : Measure E) [m.IsAddHaarMeasure] (v : Gaussian.Data (E →ᵇ ℂ) ν₀ T)

theorem NoPeaks.patch (n : NoPeaks μ ν ι c q δ d B K₁ T rank M σ₀)
    (hc : c ≤ 1/20000000) (ha : 0 < a) (ha' : a ≤ 1/100)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (ht : 0 < T)
    (g : CoreGrowth s a c H T) (r : Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T rank M σ₀)
    (ho : m O < ⊤) (hO : IsOpen O) (hp : p ∈ O)
    (even : ∀ η x, ‖v.K (-η) x‖ = ‖v.K η x‖)
    (cover : Cover μ s a c δ (baseNorm m O v))
    (hz : ∀ x ∈ O, t x < 0 → ∀ η, v.K η x = 0)
    (eqn : ∀ f, Transport.Test (O ×ˢ univ) f →
      inverseTest m O v (fun x => fderiv ℝ f x (X x) + b x * f x) = 0)
    (flow : ∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) X b (fun x => t x.1) (p,z))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ ∀ η, ∀ x ∈ U, v.K η x = 0 := by
  letI := index_nonempty V ha
  obtain ⟨C,b₁,R₀,hC,hx⟩ := control μ ν n hc ha' hd hd' g r
  obtain ⟨k,hw⟩ := Growth.weighted_of_eventual b₁.boxes b₁.hc ht.le hx
    (baseNorm_cont m v ht ho) (baseNorm_even m v even) (cover.interior μ b₁)
  exact continuation m v ht ho hw hO hp hz eqn flow

end
end OnePatch.Physical.Geometry

