import CirclePatch

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
open Laurent Laurent.Circle Frequency Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
  {c d K₁ T M : ℝ}

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

/-- The analytic and geometric inputs may depend on the selected scales.
The conclusion is uniform in the base and slope variables near (p,0). -/
theorem from_circle (ι : Type*) [DecidableEq ι] [Fintype ι] (l : ℕ) (K₁ : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (ht : 0 < T) (hd : 0 ≤ d)
    (hM : 1 ≤ M) (hm : 8*T ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℝ, 1 ≤ D ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧
    let δ := q*c^2/D
    Parameters c q (8*T) δ d B (graphShift ι (upperCost ι M)) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
    ∀ {E Y J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype J]
      {a K C₁ K₂ H : ℝ} {s : Signals V} {O : Set (E × V)} {p : E}
      {F : E → ℝ × V → ℂ} {P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
      {U W : E × V → ℝ →ᵇ ℂ} {t : E × V → ℝ}
      (m : Measure (E × V)) [m.IsAddHaarMeasure] (spray : J → Monomial (E × V)),
    0 < a → a ≤ 1/100 → CoreGrowth s a c H T →
    Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T l M σ₀ →
    Trace ht l O F P U → Cover μ s a c δ (mass m O T U) →
    m O < ⊤ → IsOpen O → (p,0) ∈ O →
    (∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2)) →
    (∀ x ∈ O, t x < 0 → ∀ᶠ z in 𝓝 0, F x.1 z = 0) →
    (∀ x ∈ O, ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ) →
    Equation spray T O U W →
    (∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) (field spray) (adjoint spray) (fun x => t x.1) ((p,0),z))) →
    ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
      Laurent.extend l (F w.1) y z =
        ∑ n ∈ Finset.range l, y^(l-1-n) • term (P w.1) n z := by
  obtain ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,n⟩ :=
    peak_choice μ ν ι l K₁ hc hc' ht hd hM hm
  have hw : q*c^2/D ≤ 1 :=
    (div_le_self (by positivity) hD).trans (mul_le_one₀ par.qmax (by positivity)
      (pow_le_one₀ hc.le par.cmax))
  refine ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,?_⟩
  intro E Y J _ _ _ _ _ _ _ _ a K C₁ K₂ H s O p F P U W t m _ spray
    ha ha' g r trace cover ho hO hp hs hz hθ eqn flow
  have cont := trace.mass_cont m ho
  obtain ⟨k,C,hg⟩ := shells μ ν n hc' ha ha' par.delta.le hw ht g r cont
    (trace.even m hO) cover
  exact polynomial_of_weight m spray trace ho hO hp hs hz hθ eqn flow (Dyadic.weighted cont hg)

end
end OnePatch.Physical.Geometry.Contour
