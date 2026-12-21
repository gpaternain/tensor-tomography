import StrongToWeak
import PolynomialPatch

namespace OnePatch.Physical.Geometry.Frequency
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

open Laurent Topology
open scoped BoundedContinuousFunction ContDiff
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {H : ℝ}
  {O : Set (E × V)} {p : E} {b : (E × V) × ℝ → ℂ}
  {X : (E × V) × ℝ → (E × V) × ℝ} {t : E × V → ℝ}
  (m : Measure (E × V)) [m.IsAddHaarMeasure]
  (v : Gaussian.Data ((E × V) →ᵇ ℂ) circleMeasure T)

theorem from_spray {l : ℕ} {J : Type*} [Fintype J] (spray : J → Monomial (E × V))
    (n : NoPeaks μ ν ι c q δ d B K₁ T l M σ₀)
    (hc : c ≤ 1/20000000) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (ht : 0 < T) (ha : 0 < a) (ha' : a ≤ 1/100)
    (g : CoreGrowth s a c H T)
    (r : Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T l M σ₀)
    (ho : m O < ⊤) (hO : IsOpen O) (hp : (p,0) ∈ O)
    {F : E → ℝ × V → ℂ} {P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    (germ : Germ ht l O F P v)
    (hs : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2))
    (cover : Cover μ s a c δ (baseNorm m O v))
    (hz : ∀ x ∈ O, t x < 0 → ∀ η, v.K η x = 0)
    (smooth : ContDiff ℝ ∞ (fun p : (E × V) × ℝ => v.K p.2 p.1))
    (eqn : Strong spray O (fun p => v.K p.2 p.1))
    (flow : ∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) (field spray) (adjoint spray) (fun x => t x.1) ((p,0),z))) :
    ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
      Laurent.extend l (F w.1) y z =
        ∑ n ∈ Finset.range l, y^(l-1-n) • term (P w.1) n z := by
  letI := index_nonempty V ha
  obtain ⟨C,b₁,R₀,hC,hx⟩ := control μ ν n hc ha' hd hd' g r
  obtain ⟨k,hw⟩ := Growth.weighted_of_eventual b₁.boxes b₁.hc ht.le hx
    (baseNorm_cont m v ht ho) (baseNorm_even m v (germ.even ht)) (cover.interior μ b₁)
  have heq := strong_to_weak spray m v ht ho hw hO smooth eqn
  obtain ⟨U,hU,hu,sub,hk⟩ := continuation m v ht ho hw hO hp hz heq.equation flow
  exact common_cone (germ.recover ht hU hu sub hk) hs

end
end OnePatch.Physical.Geometry.Frequency

