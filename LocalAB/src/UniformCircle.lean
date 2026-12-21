import LocalTrace
import ShrinkBox

namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set Recenter Boxes Concrete MeasureTheory
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {H : Site V → ℂ → ℂ}

/-- The margin in the complex frequency is simultaneous in the semiclassical
parameter, the centres and the whole six-box of real spatial slices. -/
theorem SlopeData.frequency_bound (g : SlopeData T ρ r F P H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a c : ℝ}, a ≤ 1/100 → c ≤ 1/100 → 2*a < (r/4)^2 →
      ∀ (i : Index V a) (x : Coord V), x ∈ Q V (6*c) →
      ∀ (z : ℂ), ‖z‖ ≤ 3/2 → ∀ ε : ℝ, 0 < ε →
      ‖complexIntegral T (uncut g.positive P (spatial (place a i.val x))) (z/ε)‖ ≤
        C * Real.exp ((3*T/4)/ε) := by
  haveI : ProperSpace (Site V) := FiniteDimensional.proper ℝ _
  have ht := g.positive
  have hr := g.patch
  have h₁ : T/4 < T/2 := by linarith
  obtain ⟨U,hu,_,he,_⟩ := g.localize h₁
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Site V) (r/4)).exists_bound_of_continuousOn
    hu.continuous.continuousOn
  refine ⟨T/2 * |C|,by positivity,?_⟩
  intro a c ha hc h i x hx z hz ε hε
  let w := spatial (place a i.val x)
  have hw : w ∈ ball 0 (r/4) := placed_small ha hc (by positivity) h i hx
  have hs : w ∈ ball 0 r := ball_subset_ball (by linarith) hw
  apply (translated_bound (half_pos ht) ht 2 (P w.1) w.2 (g.radius hs h₁.le)
    (g.radius hs (by linarith)) rfl hz hε).trans
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖uncut (half_pos ht) P w‖ ≤ |C|
  rw [← he hw]
  exact (hC w (ball_subset_closedBall hw)).trans (le_abs_self _)

variable [MeasurableSpace V]

/-- Buffer the complex test while retaining the exact real slice required
by the jet identities. The input can use the inner circle. -/
theorem SlopeData.real_slice (g : SlopeData T ρ r F P H)
    (μ : Measure (Phase V)) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/100)
    (h : 2*a < (r/4)^2) (i : Index V a)
    (f : Phase V → ℂ) (hf : ∀ x ∈ omega V c c 8, ContDiffAt ℝ ∞ f x)
    (he : ∀ x ∈ Q V (6*c), f (x,0) =
      complexIntegral (T/2) (uncut (half_pos g.positive) P (spatial (place a i.val x)))
        (place a i.val x).2.2.2.2) :
    ∃ k : Test μ (omega V c c 8),
      Restriction k.val T (uncut g.positive P) i c ∧
      ∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] f := by
  obtain ⟨k,hk⟩ := buffered_test μ hc f hf
  refine ⟨k,?_,hk⟩
  intro x hx
  have h₇ : (x,(0 : V)) ∈ closedOmega V c c 7 :=
    ⟨(mem_ball.mp hx).le.trans (by linarith),mem_closedBall_self (by positivity)⟩
  have ht := g.positive
  have hr := g.patch
  have hs : spatial (place a i.val x) ∈ ball (0 : Site V) r :=
    ball_subset_ball (by linarith) (placed_small ha hc' (by positivity) h i hx)
  rw [(hk _ h₇).eq_of_nhds,he x hx]
  exact (change_radius (half_pos ht) ht 2 _ _ (g.radius hs (by linarith))
    (g.radius hs (by linarith)) _).symm

end
end OnePatch.Physical.Geometry.Contour
