import TraceSignals

/-! Restricting to lines in the real slice computes the two base derivatives.
The shear contributes to the s direction only. -/
namespace OnePatch.Physical.Geometry.Contour
open Recenter Boxes Topology Laurent.Circle Concrete Filter
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 140000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {a T : ℝ} {U : Site V → ℝ →ᵇ ℂ}
    {i : Index V a} {k : Phase V → ℂ} {x : Coord V}

private theorem scaled_line (ht : 0 < T) (hU : ContDiff ℝ ∞ U)
    (hk : DifferentiableAt ℝ k (x,0))
    (hi : ∀ᶠ p in 𝓝 x, k (p,0) = integral T (U (spatial (place a i.val p))) (place a i.val p).2.2.2.2)
    (v : Coord V) (w : Site V) (r : ℝ)
    (hx : ∀ t : ℝ, spatial (place a i.val (x + t • v)) =
      spatial (place a i.val x) + t • (r • w))
    (hη : ∀ t : ℝ, (place a i.val (x + t • v)).2.2.2.2 = (place a i.val x).2.2.2.2) :
    partialD (v,0) k (x,0) =
      (r : ℂ) * integral T (direction U w (spatial (place a i.val x))) (place a i.val x).2.2.2.2 := by
  let b := spatial (place a i.val x)
  let η := (place a i.val x).2.2.2.2
  let f : Site V → ℂ := fun y => integral T (U y) η
  have he : (fun t : ℝ => k ((x,0) + t • (v,0))) =ᶠ[𝓝 0]
      (fun t => f (b + t • (r • w))) := by
    have h : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) 0 _ (by simp)
    filter_upwards [h.eventually hi] with t hp
    simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero]
    exact hp.trans (by rw [hx,hη])
  have hf : DifferentiableAt ℝ f b :=
    differentiable_transform ht η (hU.differentiable (by simp) b)
  have h : lineDeriv ℝ k (x,0) (v,0) = lineDeriv ℝ f b (r • w) := he.deriv_eq
  rw [hk.lineDeriv_eq_fderiv,hf.lineDeriv_eq_fderiv,map_smul,Complex.real_smul] at h
  rw [partialD,h,direction_eq ht hU]

theorem pullback_y (ht : 0 < T) (hU : ContDiff ℝ ∞ U)
    (hk : DifferentiableAt ℝ k (x,0))
    (hi : ∀ᶠ p in 𝓝 x, k (p,0) = integral T (U (spatial (place a i.val p))) (place a i.val p).2.2.2.2) :
    partialD (((0,1,0,0,0) : Coord V),0) k (x,0) =
      (depth a i.val : ℂ) * integral T (direction U (dirY V) (spatial (place a i.val x)))
        (place a i.val x).2.2.2.2 := by
  apply scaled_line ht hU hk hi
  · intro t
    simp [place,spatial,dirY,mul_add,add_assoc,mul_comm t]
  · intro t
    simp [place]

theorem pullback_z (ht : 0 < T) (hU : ContDiff ℝ ∞ U)
    (hk : DifferentiableAt ℝ k (x,0))
    (hi : ∀ᶠ p in 𝓝 x, k (p,0) = integral T (U (spatial (place a i.val p))) (place a i.val p).2.2.2.2)
    (e : ι → V) (j : ι) :
    partialD (((0,0,e j,0,0) : Coord V),0) k (x,0) =
      (depth a i.val : ℂ)^2 * integral T (direction U (dirZ e j) (spatial (place a i.val x)))
        (place a i.val x).2.2.2.2 := by
  rw [← Complex.ofReal_pow]
  apply scaled_line ht hU hk hi
  · intro t
    simp [place,spatial,dirZ,smul_add,add_assoc,smul_smul,sq]
    module
  · intro t
    simp [place]

end
end OnePatch.Physical.Geometry.Contour
