import IAGerms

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

theorem boundary_congr (he : ∀ x ∈ closedBall (0:E) 1, τ =ᶠ[𝓝 x] σ)
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z)) :
    ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame τ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame τ) ballFunction) z (geodesicField (leviFrame τ) z) := by
  intro z hz hv h0
  have hx := he z.1 (sphere_subset_closedBall hz)
  have hh : along (leviFrame τ) ballFunction =ᶠ[𝓝 z] along (leviFrame σ) ballFunction := by
    filter_upwards [(continuous_fst (Y := E)).continuousAt.eventually hx] with y hy
    exact congrArg (fun A : E →L[ℝ] E => fderiv ℝ ballFunction y.1 (A y.2)) hy
  have hg : geodesicField (leviFrame τ) z = geodesicField (leviFrame σ) z :=
    Prod.ext (congrArg (fun A : E →L[ℝ] E => A z.2) hx.eq_of_nhds)
      (congrArg (fun A : E →L[ℝ] E →L[ℝ] E => -A z.2 z.2) (leviFrame_congr hx).eq_of_nhds)
  rw [hg,hh.fderiv_eq]
  exact pos z hz hv (hh.eq_of_nhds.symm.trans h0)

theorem solenoidal_congr {ι : Type} [Fintype ι] {e : OrthonormalBasis ι ℝ E}
    (he : ∀ x ∈ closedBall (0:E) 1, τ =ᶠ[𝓝 x] σ ∧ k =ᶠ[𝓝 x] f)
    (sol : CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1)) :
    CovariantSolenoidal e (leviFrame τ) k (ball (0:E) 1) := by
  intro x hx j
  obtain ⟨ht,hk⟩ := he x (ball_subset_closedBall hx)
  refine Eq.trans (Finset.sum_congr rfl ?_) (sol x hx j)
  intro i _
  have h : (fun y => pair (k y) (e i) (e j)) =ᶠ[𝓝 x] (fun y => pair (f y) (e i) (e j)) :=
    hk.fun_comp (fun T => pair T (e i) (e j))
  rw [h.fderiv_eq,hk.eq_of_nhds,(leviFrame_congr ht).eq_of_nhds,
    show (leviFrame τ).σ x = (leviFrame σ).σ x from ht.eq_of_nhds]

omit [FiniteDimensional ℝ E] in
theorem data_congr (he : ∀ x ∈ closedBall (0:E) 1, k x = f x)
    (hz : ZeroData φ f) : ZeroData φ k := by
  intro z hx hv a b h
  refine Eq.trans (intervalIntegral.integral_congr ?_) (hz z hx hv a b h)
  intro t ht
  rw [uIcc_of_le (h.1.trans h.2.1).le] at ht
  exact congrArg (fun T => pair T (φ (t,z)).2 (φ (t,z)).2) (he _ (h.closed _ ht))

end
end OnePatch.Physical.Geometry.Contour
