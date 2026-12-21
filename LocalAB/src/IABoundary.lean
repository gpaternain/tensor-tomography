import IAMetric

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {σ τ : E → E →L[ℝ] E} {f k : E → RankTwo.Tensor E}
    {U : Set E} {φ : ℝ × (E × E) → E × E}

variable {A F : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- A nondegenerate maximal geodesic issued from the boundary. -/
def BoundaryChord (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (z : E × E) (T : ℝ) : Prop :=
  z.1 ∈ sphere (0:E) 1 ∧ ‖z.2‖ = 1 ∧ 0 < T ∧
    (metricFlow A U (T,z)).1 ∈ sphere (0:E) 1 ∧
      ∀ t ∈ Ioo 0 T, (metricFlow A U (t,z)).1 ∈ ball (0:E) 1

/-- Integral in base coordinates. The velocity is the time derivative
of the base trajectory, in the same coordinates as the two-tensor. -/
def I₂ (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (F : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) (T : ℝ) : ℝ :=
  let c := fun t => (metricFlow A U (t,z)).1
  ∫ t in (0:ℝ)..T, F (c t) (deriv c t) (deriv c t)

theorem boundary_data (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SmoothMetric A U) (hz : ∀ z T, BoundaryChord A U z T → I₂ A U F z T = 0) :
    zeroIntegrals A U F := by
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
  let B := fun t : ℝ => pair (inFrame σ F (ψ (t,z)).1) (ψ (t,z)).2 (ψ (t,z)).2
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
  change pair (inFrame σ F (ψ (t+a,z)).1) (ψ (t+a,z)).2 (ψ (t+a,z)).2 =
    F (ψ (t,u)).1 (deriv c t) (deriv c t)
  rw [inFrame_pair,hd,law]

/-- The boundary-to-boundary formulation of solenoidal injectivity. -/
theorem I₂_injective (dim : Module.finrank ℝ E = 3)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ U, ∀ v w, F x v w = F x w v)
    (sol : solenoidal A U F)
    (hz : ∀ z T, BoundaryChord A U z T → I₂ A U F z T = 0) :
    ∀ x ∈ closedBall (0:E) 1, F x = 0 :=
  solenoidal_injectivity dim ho hu hA hf hs sol (boundary_data ho hu hA.toSmoothMetric hz)

end
end OnePatch.Physical.Geometry.Contour
