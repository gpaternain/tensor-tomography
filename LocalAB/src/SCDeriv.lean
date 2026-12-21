import SCPrimitive

/-! The ray primitive determines the transport equation on the closure
of the covered interior, by continuity in the base with the physical
velocity fixed. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E V Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {c : VelocityChart E V} {w : E × V → ℝ}
    {u : E × Vel E → ℝ} {f : E → RankTwo.Tensor E}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

namespace SmoothPrimitive

variable (P : SmoothPrimitive u)

theorem ray_deriv (hg : Geodesic γ g) (cover : Covers γ O)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ O) (v : Vel E) :
    fderiv ℝ P.U (x,v.val) (g.σ x v.val,-g.Γ x v.val v.val) = diag (f x) v.val := by
  obtain ⟨q,t,ht,he⟩ := cover x hx v
  obtain ⟨hx,hv⟩ := hg q t ht
  have h₁ := Ray.derivative hp hc q ht
  let z := fun r => ((γ.path q r).1,(γ.path q r).2.val)
  have hz : (fun r => u (γ.path q r)) = P.U ∘ z :=
    funext fun _ => (P.unit _ _).symm
  have hn : (z t).2 ≠ 0 :=
    norm_ne_zero_iff.mp ((γ.path q t).2.property.trans_ne one_ne_zero)
  have h₂ := ((P.smooth (z t) hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    t (hx.prodMk hv)
  rw [hz] at h₁
  have h := h₂.unique h₁
  simp only [z,he,Ray.eval] at h
  exact h

theorem ray_closure (hg : Geodesic γ g) (cover : Covers γ O)
    (hf : Continuous f) (hσ : Continuous g.σ) (hΓ : Continuous g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ closure O) (v : Vel E) :
    fderiv ℝ P.U (x,v.val) (g.σ x v.val,-g.Γ x v.val v.val) = diag (f x) v.val := by
  let D := fun y => fderiv ℝ P.U (y,v.val) (g.σ y v.val,-g.Γ y v.val v.val)
  let B := fun y => diag (f y) v.val
  have hd : Continuous D := by
    have h₁ : Continuous (fun y => fderiv ℝ P.U (y,v.val)) := by
      rw [continuous_iff_continuousAt]
      intro y
      have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
      have h₂ := ((P.smooth (y,v.val) hn).fderiv_right (m := ∞) (by simp)).continuousAt
      exact h₂.comp (f := fun y => (y,v.val)) (continuousAt_id.prodMk continuousAt_const)
    exact h₁.clm_apply ((hσ.clm_apply continuous_const).prodMk
      (((hΓ.clm_apply continuous_const).clm_apply continuous_const).neg))
  have hb : Continuous B :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ (fun _ => v.val)).continuous.comp hf
  exact closure_minimal (s := O) (t := {y | D y = B y})
    (fun _ hy => P.ray_deriv hg cover hc hp hy v) (isClosed_eq hd hb) hx

theorem chart_chain (T : FrameTransport c w) (z : E × V) :
    DifferentiableAt ℝ (u ∘ c.lift) z ∧
      fderiv ℝ (u ∘ c.lift) z (T.X z) =
        fderiv ℝ P.U (z.1,(c.θ z.2).val)
          (T.g.σ z.1 (c.θ z.2).val,-T.g.Γ z.1 (c.θ z.2).val (c.θ z.2).val) := by
  let j := fun y : E × V => (y.1,(c.θ y.2).val)
  have he : u ∘ c.lift = P.U ∘ j := funext fun _ => (P.unit _ _).symm
  have hn : (j z).2 ≠ 0 := norm_ne_zero_iff.mp ((c.θ z.2).property.trans_ne one_ne_zero)
  have d := ((P.smooth (j z) hn).differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_fst.prodMk ((c.analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt.comp z
      hasFDerivAt_snd))
  rw [he]
  refine ⟨d.differentiableAt,?_⟩
  change HasFDerivAt (P.U ∘ j) _ z at d
  rw [d.fderiv]
  change fderiv ℝ P.U (j z) ((T.X z).1,
    fderiv ℝ (fun v => (c.θ v).val) z.2 (T.X z).2) = _
  rw [T.base,T.turn]

end SmoothPrimitive

/-- The covariant derivative of a one-form, without symmetrization. -/
def connectionTensor (g : RankTwo.Frame E) (a : E → Form E) (x : E) : RankTwo.Tensor E :=
  ContinuousLinearMap.uncurryLeft
    ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (((fderiv ℝ a x).comp (g.σ x)) - ((ContinuousLinearMap.compL ℝ E E ℝ) (a x)).comp (g.Γ x)))

theorem connection_diag (g : RankTwo.Frame E) (a : E → Form E) (x v : E) :
    diag (connectionTensor g a x) v = cov g a x v v := by
  rw [← RankTwo.two,pair,connectionTensor,ContinuousLinearMap.curry_uncurryLeft]
  simp [cov]

end
end OnePatch.Physical.Geometry.Contour
