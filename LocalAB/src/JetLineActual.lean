import JetLineBoxes
import JetLineRegular
import JetLineReal

/-! Translated values on all subregions of the closed 33/16-box. In
particular the same test works for the full box and for the collar,
with a constant independent of the centre, width and direction. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


def JetLines (c T h C : ℝ) (f : Phase V → ℂ) : Prop :=
  ∀ {b τ : ℝ} {u : V}, b ≤ c → |τ| ≤ 1 → ‖u‖ ≤ 1 →
  ∀ s : Set (Phase V), s ⊆ closedOmega V c b (33/16) →
    ∃ K : ℂ × ↥s → ℂ, Regular (ball 0 (c/4)) K ∧
      (∀ y : ℝ, (y : ℂ) ∈ ball (0 : ℂ) (c/4) → ∀ x : s,
        K (y,x) = f (x.val + y • (Boxes.shift τ u,(0 : V)))) ∧
      ∀ z ∈ closedBall (0:ℂ) (c/8), ∀ x : s,
        ‖K (z,x)‖ ≤ C * Real.exp ((3*T/4)/h)

theorem AffineAnalytic.jetLines (hU : AffineAnalytic r U) (ht : 0 < T)
    (i : Index V a) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    {M : ℝ} (hM : ∀ x, ‖U x‖ ≤ M) {f : Phase V → ℂ}
    (he : ∀ x ∈ closedOmega V c c 7, f x = unbuffered T U i x) :
    JetLines c T (R i)⁻¹ (T/2*M) f := by
  intro b τ u hb ht' hu s hs
  let p := fun w : ℂ × ↥s => complexPlace i (verticalShift u w.1 w.2.val)
  let η := fun w : ℂ × ↥s => jetFrequency i τ w.1 w.2.val
  refine ⟨fun w => complexIntegral (T/2) (U (p w)) (η w),?_,?_,?_⟩
  · apply hU.placed ht i ha hc' hr h Subtype.val u continuous_subtype_val _
      (jetFrequency_regular i τ continuous_subtype_val)
    intro z hz x
    exact jet_translate_complex hc hb (hs x.property) hu
      ((mem_ball_zero_iff.mp hz).le.trans (by linarith))
  · intro y hy x
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hy
    rw [he _ (jet_translate_real hc hb (hs x.property) ht' hu (by linarith : |y| ≤ c))]
    exact jetFrequency_real T U i τ u x.val y
  have hh : 0 < (R i)⁻¹ := inv_pos.mpr (by linarith [R_ge i])
  apply complex_line_margin (U := fun w => U (p w)) (η := η) ht hh (fun _ _ _ => hM _)
  intro z hz x
  exact jetFrequency_bound i hc' (hs x.property) ht'
    ((mem_closedBall_zero_iff.mp hz).trans (by linarith))

variable [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- The real restriction, the local contour formula, the translated field
and both translated base derivatives hold for one buffered test. -/
theorem Extension.jet_tests (g : Extension T ρ r F P L W) :
    ∃ (U : CSite V → ℝ →ᵇ ℂ) (C : ℝ), 0 ≤ C ∧
      ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)),
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (uncut g.positive P) i c ∧
          (∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i) ∧
          JetLines c T (R i)⁻¹ C k.val ∧
          ∀ y : ℝ, ∀ b : V, |y| ≤ 1 → ‖b‖ ≤ 1 →
            JetLines c T (R i)⁻¹ C (partialD (baseAxis y b) k.val) := by
  obtain ⟨U,hu,hk,he,test⟩ := g.tests
  obtain ⟨hU,hj⟩ := g.affine_analytic hu he
  obtain ⟨M,hm,hM,hM'⟩ := trace_jet_bound hu hk
  have ht := g.positive
  refine ⟨U,T/2*M,by positivity,hu,hk,he,?_⟩
  intro a c ha hc hc' h i μ
  obtain ⟨k,hr,hk'⟩ := test ha hc hc' h i μ
  refine ⟨k,hr,hk',hU.jetLines ht i ha hc hc' g.patch h hM
    (fun x hx => (hk' x hx).eq_of_nhds),?_⟩
  intro y b hy hb
  have hs := (scaledAxis_norm i ha y b).trans (max_le hy hb)
  apply (hj (scaledAxis i y b)).jetLines ht i ha hc hc' g.patch h (hM' _ hs)
  intro x hx
  exact baseAxis_derivative ht hu i (hk' x hx) y b

end
end OnePatch.Physical.Geometry.Contour
