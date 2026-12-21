import PMEnds
import PMThree
namespace OnePatch.Midpoint
open MeasureTheory Filter Function Module Metric Real OnePatch.Physical.Geometry.Contour
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6800
variable {p : ℕ} {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

open OnePatch.Angular.Calculus.Realization

/- Localize the data once. A slope cutoff is used only on the real side. -/
omit [MeasurableSpace X] [BorelSpace X] in
theorem real_localization {u : X × (Fin p → ℝ) → ℂ} {r : ℝ}
    (hr : 0 < r) (hu : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z) :
    ∃ (χ : X → ℂ) (f : X × (Fin p → ℝ) → ℂ) (d : ℝ),
      Continuous χ ∧ HasCompactSupport χ ∧ support χ ⊆ ball 0 r ∧
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ 0 < d ∧
      (∀ y ∈ ball 0 d, χ y = 1) ∧
      (∀ x ∈ ball 0 d, ∀ y, f (y,x) = χ y * u (y,x)) := by
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨R,hR,hU⟩ := Metric.mem_nhds_iff.mp hu
  let t := min R r / 2
  have ht : 0 < t := half_pos (lt_min hR hr)
  have htR : t < R := lt_of_lt_of_le (half_lt_self (lt_min hR hr)) (min_le_left _ _)
  have htr : t ≤ r := (half_le_self (lt_min hR hr).le).trans (min_le_right _ _)
  obtain ⟨a,ha,ca,_,oa,sa⟩ := smooth_cut_between (isCompact_closedBall (0:X) (t/2))
    isOpen_ball (closedBall_subset_ball (half_lt_self ht))
  obtain ⟨b,hb,cb,_,ob,sb⟩ := smooth_cut_between
    (isCompact_closedBall (0:Fin p → ℝ) (t/2)) isOpen_ball
    (closedBall_subset_ball (half_lt_self ht))
  let χ := fun y => (a y : ℂ)
  let f := fun z : X × (Fin p → ℝ) => χ z.1 * (b z.2 : ℂ) * u z
  have hs : support f ⊆ ball (0 : X × (Fin p → ℝ)) t := by
    change support f ⊆ ball ((0:X),(0:Fin p → ℝ)) t
    rw [← ball_prod_same]
    intro z hz
    exact ⟨sa (show a z.1 ≠ 0 from fun he => hz (by simp [f,χ,he])),
      sb (show b z.2 ≠ 0 from fun he => hz (by simp [f,he]))⟩
  have hχ : support χ ⊆ support a := fun x hx he => hx (by simp [χ,he])
  refine ⟨χ,f,t/2,Complex.continuous_ofReal.comp ha.continuous,ca.mono hχ,
    (hχ.trans sa).trans (ball_subset_ball htr),contDiff_iff_contDiffAt.mpr ?_,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ t)
      (hs.trans ball_subset_closedBall),half_pos ht,?_,?_⟩
  · intro z
    by_cases hz : z ∈ ball 0 R
    · have h1 : ContDiff ℝ ∞ (fun z : X × (Fin p → ℝ) => χ z.1) :=
        Complex.ofRealCLM.contDiff.comp (ha.comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ (fun z : X × (Fin p → ℝ) => (b z.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hb.comp contDiff_snd)
      exact (h1.mul h2).contDiffAt.mul (hU hz)
    have h0 : z ∉ tsupport f := fun h => hz (closedBall_subset_ball htR
      (closure_minimal (hs.trans ball_subset_closedBall) isClosed_closedBall h))
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (not_mem_tsupport_iff_eventuallyEq.mp h0)
  · intro y hy
    simp [χ,oa y (ball_subset_closedBall hy)]
  · intro x hx y
    simp [f,ob x (ball_subset_closedBall hx)]

end
end OnePatch.Midpoint
