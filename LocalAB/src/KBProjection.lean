import KPrimitive

/-! Repeated base derivatives commute with finite sampling and retain
positive homogeneity in velocity. -/
namespace OnePatch.Physical.Geometry.Contour.BoundaryJet
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E × Vel E → ℝ}

private theorem tensor_along (P : TensorPrimitive k u) (x e : E) (n : ℕ) (v : E) (hv : v ≠ 0) :
    HasDerivAt (fun t : ℝ => iteratedFDeriv ℝ n P.U (x + t • e,v) (fun _ => (e,0)))
      (iteratedFDeriv ℝ (n+1) P.U (x,v) (fun _ => (e,0))) 0 := by
  let C := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E) ℝ (fun _ => (e,0))
  have h₁ : HasDerivAt (fun t : ℝ => (x + t • e,v)) (e,0) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x).prodMk
      (hasDerivAt_const (0:ℝ) v)
    rw [one_smul] at h
    exact h
  have h₂ : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n P.U) (x + (0:ℝ) • e,v) :=
    (P.smooth (x + (0:ℝ) • e,v) hv).iteratedFDeriv_right (m := ∞) (i := n) (by norm_cast)
  have h := C.hasFDerivAt.comp_hasDerivAt 0
    ((h₂.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 h₁)
  simp only [zero_smul,add_zero] at h
  exact h

theorem tensor_projected (P : TensorPrimitive k u) (s : Sampler E k) (x e : E) (n : ℕ) :
    s.proj (fun v => iteratedFDeriv ℝ n (P.normalize s).U (x,v.val) (fun _ => (e,0))) = 0 := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply,TensorPrimitive.unit]
    exact s.kill (fun v => u (x,v))
  | succ n ih =>
    funext v
    let W := P.normalize s
    let A := fun y : E => fun i : s.points =>
      iteratedFDeriv ℝ n W.U (y,i.val.val) (fun _ => (e,0))
    let B := fun i : s.points =>
      iteratedFDeriv ℝ (n+1) W.U (x,i.val.val) (fun _ => (e,0))
    let L := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (fun _ => v.val)).comp
      s.lift
    have d : HasDerivAt (fun t : ℝ => A (x + t • e)) B 0 :=
      hasDerivAt_pi.mpr fun i => tensor_along W x e n i.val.val
        (norm_ne_zero_iff.mp (i.val.property.trans_ne one_ne_zero))
    have h := L.hasFDerivAt.comp_hasDerivAt 0 d
    have he : L ∘ (fun t : ℝ => A (x + t • e)) = (fun _ => (0:ℝ)) :=
      funext fun t => congrFun (ih (x + t • e)) v
    rw [he] at h
    exact h.unique (hasDerivAt_const _ _)

private theorem tensor_homogeneous (P : TensorPrimitive k u) (x e : E) (n : ℕ) (w : Vel E)
    {r : ℝ} (hr : 0 < r) :
    iteratedFDeriv ℝ n P.U (x,r • w.val) (fun _ => (e,0)) =
      r^k * iteratedFDeriv ℝ n P.U (x,w.val) (fun _ => (e,0)) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedFDeriv_zero_apply,P.homogeneous x w r hr,P.unit]
  | succ n ih =>
    have hn : w.val ≠ 0 := norm_ne_zero_iff.mp (w.property.trans_ne one_ne_zero)
    have h := tensor_along P x e n (r • w.val) (smul_ne_zero hr.ne' hn)
    exact h.unique (((tensor_along P x e n w.val hn).const_mul (r^k)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ih (x + t • e)))

theorem tensor_radial (P : TensorPrimitive k u) (x e : E) (n : ℕ) (v : E) (hv : v ≠ 0)
    (h : ∀ w : Vel E, iteratedFDeriv ℝ n P.U (x,w.val) (fun _ => (e,0)) = 0) :
    iteratedFDeriv ℝ n P.U (x,v) (fun _ => (e,0)) = 0 := by
  have he := tensor_homogeneous P x e n (OnePatch.Boundary.direction v hv) (norm_pos_iff.mpr hv)
  rw [h,mul_zero] at he
  have hz : ‖v‖ • (OnePatch.Boundary.direction v hv).val = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  rw [hz] at he
  exact he

end
end OnePatch.Physical.Geometry.Contour.BoundaryJet
