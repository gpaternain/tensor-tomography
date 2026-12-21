import IRFlowData
import Mathlib.Analysis.Calculus.ContDiff.RCLike
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

variable {ψ : ℝ × (E × E) → E × E} {S : Set ℝ}

def Equation (g : Frame E) (φ : ℝ × (E × E) → E × E) (r : ℝ) : Prop :=
  ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closedBall (0:E) r → ‖(φ (s,z)).2‖ = 1 →
    ∀ᶠ u in 𝓝 s, HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (u,z))) u

/-- Two extensions agree on every connected interval through time zero
on which just one of them stays in the common domain of the equation. -/
theorem GlobalFlow.agree_on (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hφ : Equation g φ R) (hψ : Equation g ψ R)
    (hS : IsPreconnected S) (h₀ : 0 ∈ S) (hu : ‖z.2‖ = 1)
    (hp : ∀ s ∈ S, (φ (s,z)).1 ∈ closedBall (0:E) R) :
    ∀ s ∈ S, φ (s,z) = ψ (s,z) := by
  let C := {s : ℝ | φ (s,z) = ψ (s,z)}
  have hc : IsClosed C := isClosed_eq
    (H.smooth.continuous.comp (continuous_id.prodMk continuous_const))
    (J.smooth.continuous.comp (continuous_id.prodMk continuous_const))
  have hX : ContDiff ℝ 1 (geodesicField g) :=
    (((hσ.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      ((((hΓ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg)).of_le
      (by simp)
  have local_eq (s : ℝ) (hs : s ∈ S) (he : s ∈ C) : s ∈ interior C := by
    change φ (s,z) = ψ (s,z) at he
    obtain ⟨K,U,hU,hL⟩ := (hX.contDiffAt (x := φ (s,z))).exists_lipschitzOnWith
    have h₁ := hφ s z (hp s hs) ((H.speed s z).trans hu)
    have h₂ := hψ s z (by rw [← he]; exact hp s hs) ((J.speed s z).trans hu)
    have hu₁ := h₁.self_of_nhds.continuousAt.eventually hU
    rw [he] at hU
    have hu₂ := h₂.self_of_nhds.continuousAt.eventually hU
    have hj : (fun t => φ (t,z)) =ᶠ[𝓝 s] (fun t => ψ (t,z)) :=
      ODE_solution_unique_of_eventually (v := fun _ => geodesicField g) (s := fun _ => U)
        (Eventually.of_forall fun _ => hL) (h₁.and hu₁) (h₂.and hu₂) he
    exact mem_interior_iff_mem_nhds.mpr hj
  have hsub : S ⊆ interior C ∪ Cᶜ := fun s hs =>
    (em (s ∈ C)).imp_left (local_eq s hs)
  have hi : S ⊆ interior C := hS.subset_left_of_subset_union isOpen_interior hc.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hsub
    ⟨0,h₀,local_eq 0 h₀ (by simp [C,H.init,J.init])⟩
  exact fun s hs => show s ∈ C from interior_subset (hi hs)

theorem GlobalFlow.agree (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hS : IsPreconnected S) (h₀ : 0 ∈ S) (hu : ‖z.2‖ = 1)
    (hp : ∀ s ∈ S, (φ (s,z)).1 ∈ closedBall (0:E) 1) :
    ∀ s ∈ S, φ (s,z) = ψ (s,z) :=
  H.agree_on J hσ hΓ H.ode.self_of_nhds J.ode.self_of_nhds hS h₀ hu hp


end
end OnePatch.Physical.Geometry.Contour.RayBall
