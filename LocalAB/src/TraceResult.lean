import TraceCell
import RankLine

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

/-- The scales are chosen before the trace, the physical radius a and the
cutoff bounds K, C₁, K₂. K₁ must be fixed independently of these choices. -/
theorem local_polynomial (ι : Type*) [DecidableEq ι] [Fintype ι] (l : ℕ) (K₁ : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (ht : 0 < T) (hd : 0 ≤ d)
    (hM : 1 ≤ M) (hm : 8*T ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℝ, 1 ≤ D ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧
    let δ := q*c^2/D
    Parameters c q (8*T) δ d B (graphShift ι (upperCost ι M)) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
    ∀ {Y J : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype J]
      {a K C₁ K₂ : ℝ} {E : ι → V}
      {F : Space V → ℝ × V → ℂ} {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
      {U W : Site V → ℝ →ᵇ ℂ}
      (m : Measure (Site V)) [m.IsAddHaarMeasure] (spray : J → Monomial (Site V)),
    let O := region V a c
    0 < a → a ≤ 1/100 →
    Trace ht l O F P U →
    (∀ x : Site V, x.1.1 < 0 → U x = 0) →
    Cells μ ν E U a c q δ d K C₁ K₁ K₂ T l M σ₀ →
    (∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2)) →
    (∀ x ∈ O, ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ) →
    Equation spray T O U W →
    (∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box Y (O ×ˢ univ) (field spray) (adjoint spray) (fun x => x.1.1.1) (0,z))) →
    ∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V), y ≠ 0 → y⁻¹ • z = w.2 →
      Laurent.extend l (F w.1) y z =
        ∑ n ∈ Finset.range l, y^(l-1-n) • term (P w.1) n z := by
  obtain ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,n⟩ :=
    peak_choice μ ν ι l K₁ hc hc' ht hd hM hm
  have hw : q*c^2/D ≤ 1 :=
    (div_le_self (by positivity) hD).trans (mul_le_one₀ par.qmax (by positivity)
      (pow_le_one₀ hc.le par.cmax))
  refine ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,?_⟩
  intro Y J _ _ _ a K C₁ K₂ E F P U W m _ spray O ha ha' trace hz cell hs hθ eqn flow
  let s := signals ht E trace.smooth trace.compact hz
  obtain ⟨H,g⟩ := signals_growth ht E trace.smooth trace.compact hz hc' a
  have r := to_realizes μ ν par ht trace.smooth trace.compact hz cell
  have dom : Dominates s a c T U := fun _ _ _ _ => le_rfl
  have cover := shell_cover μ m ht trace.smooth trace.compact g dom ha hc (q*c^2/D)
  have patch := base_patch m ha (show 0 < c/100 by positivity)
  have ho : m O < ⊤ := patch.1
  have hO : IsOpen O := patch.2.1
  have hp : ((0 : Space V),(0 : V)) ∈ O := patch.2.2
  have cont := trace.mass_cont m ho
  obtain ⟨k,C,hg⟩ := shells μ ν n hc' ha ha' par.delta.le hw ht g r cont
    (trace.even m hO) cover
  exact polynomial_of_trace (t := fun x => x.1.1) m spray trace ho hO hp hs
    (fun x _ => hz x) hθ eqn flow (Dyadic.weighted cont hg)

end
end OnePatch.Physical.Geometry.Contour
