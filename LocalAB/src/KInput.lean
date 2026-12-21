import IABoundary
import KFamily
import Polarization

/-! The transform of a tensor in base coordinates and its expression
along maximal chords of the geodesic flow in a smooth frame. -/

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

section Frame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : E → E →L[ℝ] E} {m : ℕ} {F : E → E [×m]→L[ℝ] ℝ} {U : Set E}

/-- Pull back every covariant slot by the frame. -/
def tensorInFrame {m : ℕ} (σ : E → E →L[ℝ] E) (F : E → E [×m]→L[ℝ] ℝ) (x : E) :=
  (F x).compContinuousLinearMap (fun _ => σ x)

theorem tensorInFrame_smooth (hσ : ContDiffOn ℝ ∞ σ U) (hf : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (tensorInFrame σ F) U := by
  let L := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin m => E) (fun _ : Fin m => E) ℝ
  have hd : ContDiff ℝ ∞ L := ContinuousMultilinearMap.contDiff
    (𝕜 := ℝ) (ι := Fin m) (E := fun _ => E →L[ℝ] E)
    (F := (E [×m]→L[ℝ] ℝ) →L[ℝ] E [×m]→L[ℝ] ℝ) (n := ∞) L
  have h : ContDiffOn ℝ ∞ (fun x => fun _ : Fin m => σ x) U :=
    contDiffOn_pi.mpr (fun _ => hσ)
  exact (hd.comp_contDiffOn h).clm_apply hf

theorem tensorInFrame_symmetric {x : E} (hs : Polarization.Symmetric (F x)) :
    Polarization.Symmetric (tensorInFrame σ F x) := by
  intro v π
  exact hs (fun i => σ x (v i)) π

theorem tensorInFrame_zero {x : E} (hi : (σ x).IsInvertible) (he : tensorInFrame σ F x = 0) :
    F x = 0 := by
  apply ContinuousMultilinearMap.ext
  intro v
  let w := fun i => (σ x).inverse (v i)
  have hv : (fun i => σ x (w i)) = v := funext fun i =>
    (hi.inverse_apply_eq.mp (rfl : (σ x).inverse (v i) = w i)).symm
  have h := DFunLike.congr_fun he w
  change F x (fun i => σ x (w i)) = 0 at h
  rw [hv] at h
  exact h

end Frame

open Metric Glancing RayBall
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {m : ℕ} {F : E → E [×m]→L[ℝ] ℝ}

/-- The velocity in this integral is the time derivative of the base curve. -/
def Iₘ {m : ℕ} (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (F : E → E [×m]→L[ℝ] ℝ) (z : E × E) (T : ℝ) : ℝ :=
  let c := fun t => (metricFlow A U (t,z)).1
  ∫ t in (0:ℝ)..T, diag (F (c t)) (deriv c t)

theorem tensor_boundary_data (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SmoothMetric A U) (hz : ∀ z T, BoundaryChord A U z T → Iₘ A U F z T = 0) :
    RayBall.TensorZeroData (metricFlow A U) (tensorInFrame (metricFrame A U) F) := by
  let ψ := metricFlow A U
  let σ := metricFrame A U
  have H := metricFlow_spec ho hu hA
  intro z _ hv a b h
  let u := ψ (a,z)
  let T := b-a
  have ht : 0 < T := sub_pos.mpr (h.1.trans h.2.1)
  have hw : ‖u.2‖ = 1 := (H.speed a z).trans hv
  have law (t : ℝ) : ψ (t,u) = ψ (t+a,z) := by
    exact (H.law a t z).trans (congrArg (fun s => ψ (s,z)) (add_comm a t))
  have last : ψ (T,u) = ψ (b,z) := by rw [law,show T + a = b from sub_add_cancel b a]
  have hc : BoundaryChord A U u T := by
    refine ⟨h.2.2.1,hw,ht,?_,?_⟩
    · change (ψ (T,u)).1 ∈ _
      rw [last]
      exact h.2.2.2.1
    · intro t h'
      change (ψ (t,u)).1 ∈ _
      rw [law]
      exact h.2.2.2.2 _ ⟨lt_add_of_pos_left _ h'.1,lt_sub_iff_add_lt.mp h'.2⟩
  let B := fun t : ℝ => diag (tensorInFrame σ F (ψ (t,z)).1) (ψ (t,z)).2
  let c := fun t => (ψ (t,u)).1
  change (∫ t in a..b, B t) = 0
  have eq := intervalIntegral.integral_comp_add_right B (a := 0) (b := T) a
  rw [zero_add,show T+a = b from sub_add_cancel b a] at eq
  rw [← eq]
  refine Eq.trans (intervalIntegral.integral_congr ?_) (hz u T hc)
  intro t ht'
  rw [uIcc_of_le ht.le] at ht'
  have hclosed : (ψ (t,u)).1 ∈ closedBall (0:E) 1 := by
    rw [law]
    exact h.closed _ ⟨le_add_of_nonneg_left ht'.1,le_sub_iff_add_le.mp ht'.2⟩
  have hd' : HasDerivAt c (σ (ψ (t,u)).1 (ψ (t,u)).2) t :=
    (H.ode.self_of_nhds t u hclosed ((H.speed t u).trans hw)).self_of_nhds.fst
  have hd := hd'.deriv
  change diag (F (ψ (t+a,z)).1) (σ (ψ (t+a,z)).1 (ψ (t+a,z)).2) =
    diag (F (ψ (t,u)).1) (deriv c t)
  rw [hd,law]

end
end OnePatch.Physical.Geometry.Contour
