import ABDefs

/-! Passing between the mixed germ and the two local extension formats. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric OnePatch.Boundary OnePatch.RankTwo
open OnePatch.Midpoint
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- A mixed germ at zero gives the fixed product ball used by the
Taylor estimates, shrinking the two radii simultaneously. -/
theorem Mixed.toJoint {u : X × (Fin n → ℝ) → ℝ} (h : Mixed u 0) :
    Joint (fun z => (u z : ℂ)) := by
  obtain ⟨W,hw,he⟩ := h
  have h0 : realAngles (0 : Fin n → ℝ) = 0 := by ext; simp [realAngles]
  change ∀ᶠ z in 𝓝 ((0 : X),realAngles (0 : Fin n → ℝ)), _ at hw
  rw [h0] at hw
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp he
  have hg (y : X) (hy : y ∈ ball 0 (min r s))
      (z : Fin n → ℂ) (hz : z ∈ ball 0 (min r s)) :
      ContDiffAt ℝ ∞ W (y,z) ∧ DifferentiableAt ℂ (fun w => W (y,w)) z := by
    apply hr'
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨ball_subset_ball (min_le_left r s) hy, ball_subset_ball (min_le_left r s) hz⟩
  refine ⟨W,min r s,lt_min hr hs,fun y hy z hz => (hg y hy z hz).1,
    fun y hy z hz => (hg y hy z hz).2.differentiableWithinAt,?_⟩
  intro y hy x hx
  refine hs' (a := (y,x)) ?_
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨ball_subset_ball (min_le_right r s) hy, ball_subset_ball (min_le_right r s) hx⟩

/-- Recover a mixed germ from the slope extension furnished by the
angular estimate. Only the real-valued restriction of the germ is used. -/
theorem JointChart.toMixed {F : Space Z → ℝ × Z → ℂ} (h : JointChart F)
    (hr : ∀ x y, ((F x y).re : ℂ) = F x y) :
    ∃ (n : ℕ) (B : (ℝ × Z) ≃L[ℝ] (Fin n → ℝ)),
      Mixed (fun z => (F z.1 (B.symm z.2)).re) 0 := by
  obtain ⟨k,v,A,B,⟨W,r,hpos,hs,hh,he⟩,eq⟩ := h
  have h0 : realAngles (0 : Fin k → ℝ) = 0 := by ext; simp [realAngles]
  have hA : ∀ᶠ x in 𝓝 0, A x ∈ ball 0 r :=
    A.continuous.continuousAt.eventually (isOpen_ball.eventually_mem (by simp [hpos]))
  refine ⟨k,B,fun z => W (A z.1,z.2),?_,?_⟩
  · change ∀ᶠ z in 𝓝 ((0 : Space Z),realAngles (0 : Fin k → ℝ)), _
    rw [h0]
    filter_upwards [continuousAt_fst.tendsto.eventually hA,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self hpos))]
        with z hx hz
    exact ⟨(hs _ hx _ hz).comp z ((A.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt,
      (hh _ hx).differentiableAt (isOpen_ball.mem_nhds hz)⟩
  · filter_upwards [continuousAt_fst.tendsto.eventually hA,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem (mem_ball_self hpos))]
        with z hx hz
    change W (A z.1,realAngles z.2) = _
    rw [he _ hx _ hz,hr,← eq,B.apply_symm_apply]

/-- Convert the mixed germ to the common Taylor and holomorphy radius
required by the one-sided contour estimate. -/
theorem Mixed.singleExtension {F : Space Z → ℝ × Z → ℂ}
    (B : (ℝ × Z) ≃L[ℝ] (Fin n → ℝ))
    (h : Mixed (fun z => (F z.1 (B.symm z.2)).re) 0)
    (hr : ∀ x y, ((F x y).re : ℂ) = F x y) :
    SingleExtension F := by
  let A := ContinuousLinearMap.id ℝ (Space Z)
  obtain ⟨v,B',_,hv,_,hB',eq⟩ :=
    h.toJoint.normalize_chart (r := 1) (b := 1) (F := F) A B.toContinuousLinearMap
      B.symm.toContinuousLinearMap B.symm_apply_apply (fun x _ y _ => by
        change ((F x (B.symm (B y))).re : ℂ) = F x y
        rw [B.symm_apply_apply,hr])
  exact SingleExtension.of_joint hv A B' hB' one_pos one_pos eq

end
end OnePatch.Physical.Geometry.Contour
