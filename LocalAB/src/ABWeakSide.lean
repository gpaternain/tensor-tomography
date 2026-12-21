import ABSlopeGerm

/-! The weaker hypothesis following Theorem B. A fibrewise identity on an
open set varying with x suffices. Neither the direction nor the tensor
representing the fibre is required to depend continuously on x. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric OnePatch.Boundary OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ}
    {c : VelocityChart E (Fin n → ℝ)} {u : E × (Fin n → ℝ) → ℝ}
    {p : E × (Fin n → ℝ)} {s : E → ℝ} {r : ℝ}

/-- On the negative side, fibrewise vanishing near a single direction
implies vanishing as a germ at the central direction. -/
theorem AngularBall.zero_side (h : AngularBall u p r)
    (hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, ∀ᶠ w in 𝓝 v, u (x,w) = 0) :
    ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, ∀ᶠ z in 𝓝 (x,v), u z = 0 := by
  have hv : p.2 ∈ ball p.2 r := mem_ball_self h.1
  filter_upwards [hs,side.eventually_nhds,h.analytic.eventually_nhds] with x hx hx' ha
  intro hneg
  refine ⟨p.2,hv,?_⟩
  have hn := hx.continuousAt.eventually (gt_mem_nhds hneg)
  filter_upwards [continuousAt_fst.tendsto.eventually hn,
    continuousAt_fst.tendsto.eventually hx',continuousAt_fst.tendsto.eventually ha,
    continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem hv)] with z hz hr hang hm
  obtain ⟨v,hv',he⟩ := hr hz
  exact hang.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0 : ℝ))) (convex_ball _ _).isPreconnected hv' he hm

/-- Fibrewise tensor agreement on open angular subsets implies joint
regularity at a direction in the original ball. Finite interpolation
supplies smooth coefficients on a base neighborhood of every such point. -/
theorem AngularBall.tensor_side [FiniteDimensional ℝ E] (h : AngularBall u p r)
    (hs : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ s x)
    (side : ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, ∃ b : E [×k]→L[ℝ] ℝ,
      ∀ᶠ w in 𝓝 v, u (x,w) = diag b (c.θ w).val) :
    ∀ᶠ x in 𝓝 p.1, s x < 0 → ∃ v ∈ ball p.2 r, Regular (c.tensorFields k) u (x,v) := by
  have hv : p.2 ∈ ball p.2 r := mem_ball_self h.1
  let Q (x : E) (a : E [×k]→L[ℝ] ℝ) := ∃ v ∈ ball p.2 r,
    ∀ᶠ w in 𝓝 v, u (x,w) = diag a (c.θ w).val
  let b (x : E) := Classical.epsilon (Q x)
  have hc : Tendsto (fun x => (x,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hs,side.eventually_nhds,h.analytic.eventually_nhds,
    hc.eventually h.mixed.smooth.eventually_nhds] with x hx hx' ha hu
  intro hneg
  refine ⟨p.2,hv,c.regular_of_tensor_germ k ?_ b ?_⟩
  · rw [nhds_prod_eq,eventually_prod_iff] at hu
    obtain ⟨a,ha',d,hd,huw⟩ := hu
    filter_upwards [hd] with v hv'
    filter_upwards [ha'] with y hy
    exact (huw hy hv').comp y (contDiffAt_id.prodMk contDiffAt_const)
  · have hn := hx.continuousAt.eventually (gt_mem_nhds hneg)
    filter_upwards [continuousAt_fst.tendsto.eventually hn,
      continuousAt_fst.tendsto.eventually hx',continuousAt_fst.tendsto.eventually ha,
      continuousAt_snd.tendsto.eventually (isOpen_ball.eventually_mem hv)] with z hz hr hang hm
    obtain ⟨v₀,hv₀,a,he₀⟩ := hr hz
    have hq : Q z.1 (b z.1) := Classical.epsilon_spec (show ∃ a, Q z.1 a from ⟨a,v₀,hv₀,he₀⟩)
    obtain ⟨v,hv',he⟩ := hq
    exact hang.eqOn_of_preconnected_of_eventuallyEq
      (c.tensor_analytic (b z.1)) (convex_ball _ _).isPreconnected hv' he hm

#print axioms AngularBall.zero_side
#print axioms AngularBall.tensor_side
end
end OnePatch.Physical.Geometry.Contour
