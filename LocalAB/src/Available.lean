import TraceResult
import SmoothGerm

namespace OnePatch.Physical.Geometry.Contour
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
open Laurent Laurent.Circle Frequency Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]
  (m : Measure (Site V)) [m.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

/-- A rank-two input to the local theorem. The contour and spray can be
chosen after the small scales. The germ is fixed before all scales. -/
def Available (F : Space V → ℝ × V → ℂ) : Prop :=
  (∀ᶠ z in 𝓝 (0 : ℝ × V), ∀ᶠ x in 𝓝 (0 : Space V),
    ContDiffAt ℝ ∞ (fun u => (F u z).re) x) ∧
  ∃ (n : ℕ) (c d M K₁ T : ℝ) (ht : 0 < T),
    0 < c ∧ c ≤ 1/20000000 ∧ 0 ≤ d ∧ 1 ≤ M ∧ 8*T ≤ M ∧
    ∀ B D q σ₀ : ℝ, 0 < B → 1 ≤ D → 0 < q → q ≤ 1/100 → 0 < σ₀ →
    let δ := q*c^2/D
    Parameters c q (8*T) δ d B (graphShift (Fin n) (upperCost (Fin n) M)) →
    ∃ (a K C₁ K₂ : ℝ) (e : Fin n → V) (P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
      (U W : Site V → ℝ →ᵇ ℂ) (j : ℕ) (spray : Fin j → Monomial (Site V)),
    let O := region V a c
    0 < a ∧ a ≤ 1/100 ∧
    Trace ht 2 O F P U ∧
    (∀ x : Site V, x.1.1 < 0 → U x = 0) ∧
    Cells μ ν e U a c q δ d K C₁ K₁ K₂ T 2 M σ₀ ∧
    (∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)),
      HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2)) ∧
    (∀ x ∈ O, ∀ θ, HasDerivAt (U x) (Complex.I * point T θ * W x θ) θ) ∧
    Equation spray T O U W ∧
    (∀ z ∈ Icc (-(2*T)) (2*T), Nonempty
      (Transport.Box (Site V) (O ×ˢ univ) (field spray) (adjoint spray) (fun x => x.1.1.1) (0,z)))

abbrev Velocity (V : Type) := ℝ × (ℝ × V)

include m in
theorem rank_two {F : Space V → ℝ × V → ℂ} (r : Available μ ν F) :
    ∃ b : Space V → Velocity V →L[ℝ] ℝ, ContDiff ℝ ∞ b ∧
      ∀ᶠ w in 𝓝 ((0 : Space V),(0 : ℝ × V)), ∀ (y : ℝ) (z : ℝ × V),
        y ≠ 0 → y⁻¹ • z = w.2 → (Laurent.extend 2 (F w.1) y z).re = b w.1 (y,z) := by
  obtain ⟨samples,n,c,d,M,K₁,T,ht,hc,hc',hd,hM,hm,h⟩ := r
  obtain ⟨B,hB,D,hD,q,hq,hq',par,σ₀,hσ,thm⟩ :=
    local_polynomial μ ν (Fin n) 2 K₁ hc hc' ht hd hM hm
  obtain ⟨a,K,C₁,K₂,e,P,U,W,j,spray,ha,ha',trace,hz,cell,hs,hθ,eqn,flow⟩ :=
    h B D q σ₀ hB hD hq hq' hσ par
  have iden := thm m spray ha ha' trace hz cell hs hθ eqn flow
  obtain ⟨b,hb,he⟩ := smooth_germ (rank_line_smooth iden samples)
  refine ⟨b,hb,?_⟩
  filter_upwards [rank_line iden, (continuous_fst.tendsto
    ((0 : Space V),(0 : ℝ × V))).eventually he] with w hw hew
  intro y z hy hz'
  rw [hw y z hy hz',show line (P w.1) = b w.1 from hew]

end
end OnePatch.Physical.Geometry.Contour
