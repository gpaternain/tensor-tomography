import PatchConclusion
import CircleReality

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
open Topology
open scoped ComplexConjugate

def PatchTheorem (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q δ d B K₁ T rank M σ₀ : ℝ)
    (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
    ∀ {s : Signals V} {a H K C₁ K₂ : ℝ} {O : Set E} {p : E}
      {b : E × ℝ → ℂ} {X : E × ℝ → E × ℝ} {t : E → ℝ}
      {ν₀ : Measure ℝ} [SFinite ν₀]
      (m : Measure E) [m.IsAddHaarMeasure] (v : Gaussian.Data (E →ᵇ ℂ) ν₀ T),
      0 < a → a ≤ 1/100 → CoreGrowth s a c H T →
      Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T rank M σ₀ →
      m O < ⊤ → IsOpen O → p ∈ O →
      (∀ η x, ‖v.K (-η) x‖ = ‖v.K η x‖) →
      Cover μ s a c δ (baseNorm m O v) →
      (∀ x ∈ O, t x < 0 → ∀ η, v.K η x = 0) →
      (∀ f, Transport.Test (O ×ˢ univ) f →
        inverseTest m O v (fun x => fderiv ℝ f x (X x) + b x * f x) = 0) →
      (∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
        (Transport.Box Y (O ×ˢ univ) X b (fun x => t x.1) (p,z))) →
      ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ ∀ η, ∀ x ∈ U, v.K η x = 0

theorem local_conclusion (ι : Type*) [DecidableEq ι] [Fintype ι] (rank K₁ : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (hT : 0 < T) (hd : 0 ≤ d)
    (hM : 1 ≤ M) (hm : 8*T ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℝ, 1 ≤ D ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧
      let δ := q*c^2/D
      Parameters c q (8*T) δ d B (graphShift ι (upperCost ι M)) ∧
      ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y],
          PatchTheorem μ ν ι c q δ d B K₁ T rank M σ₀ E Y := by
  obtain ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,n⟩ :=
    peak_choice μ ν ι rank K₁ hc hc' hT hd hM hm
  have hw : q*c^2/D ≤ 1 :=
    (div_le_self (by positivity) hD).trans (mul_le_one₀ par.qmax (by positivity)
      (pow_le_one₀ hc.le par.cmax))
  refine ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,?_⟩
  intro E Y _ _ _ _ _ _ _ s a H K C₁ K₂ O p b X t ν₀ _ m _ v ha ha' g r ho hO hp he hv hz eqn flow
  exact n.patch μ ν m v hc' ha ha' par.delta.le hw hT g r ho hO hp he hv hz eqn flow

end
end OnePatch.Physical.Geometry

