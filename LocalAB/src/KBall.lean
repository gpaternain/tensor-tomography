import KStrict
import KFamily
import NBall

/-! The arbitrary-rank potential theorem in ball coordinates.
The flow used throughout may be any complete extension agreeing on a collar. -/
namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {σ τ : E → E →L[ℝ] E} {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {U : Set E} {φ : ℝ × (E × E) → E × E}

/-- A smooth symmetric potential in the orthonormal frame. -/
def FramePotential (σ : E → E →L[ℝ] E) (f : E → E [×(k+1)]→L[ℝ] ℝ) : Prop :=
  ∃ a : E → E [×k]→L[ℝ] ℝ, (∀ x, Polarization.Symmetric (a x)) ∧ ContDiff ℝ ∞ a ∧
    (∀ x ∈ sphere (0:E) 1, a x = 0) ∧ EqOn f (Covariant.ds (leviFrame σ) a) (ball (0:E) 1)

theorem tensor_global_potential
    (dim : 3 ≤ Module.finrank ℝ E)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (H : GlobalFlow (leviFrame σ) φ) (he : Escapes φ) (hn : ClosedNoConjugate φ)
    (hz : TensorZeroData φ f) : FramePotential σ f := by
  letI : Fact (Module.finrank ℝ E = Module.finrank ℝ E - 1 + 1) := ⟨by omega⟩
  let g := leviFrame σ
  have hsigma : ContDiff ℝ ∞ g.σ := hσ
  have hΓ : ContDiff ℝ ∞ g.Γ := leviFrame_smooth hσ hinv
  have metric := leviFrame_metric σ
  have skew (x v : E) : ⟪v,g.Γ x v v⟫ = 0 := by
    change ⟪v,(leviFrame σ).Γ x v v⟫ = 0
    linarith [metric x v v v]
  have bd := strict_ball pos
  obtain ⟨γ,R,hg,cover,paths,length,zero,ends,hpaths⟩ :=
    RayBall.tensor_family H.smooth H.init H.speed H.ode.self_of_nhds he hsigma bd hz
  obtain ⟨_,_,_,env,hK₁,hsub₁,hi⟩ :=
    surround_existsN (show 0 < Module.finrank ℝ E by omega) H he hsigma hΓ hinv bd hn
  obtain ⟨K,q₀,κ,hK,hsub,hκ,charts⟩ := env.coordinatesN dim hK₁ hsub₁ hi skew
  letI := raySpace_connectedN (le_trans (by decide : 2 ≤ 3) dim) q₀
  letI := raySpace_noncompactN (le_trans (by decide : 2 ≤ 3) dim) q₀
  have hb (x : E) : x ∈ γ.bd ↔ ballFunction x = 0 := by rw [ends,ball_zero]
  rw [← closure_ball (0:E) one_ne_zero] at hpaths hsub
  obtain ⟨a,ha,hd,hb',eq⟩ := tensor_strict_potential (le_trans (by decide : 2 ≤ 3) dim)
    hg cover hf hs paths length zero bd hb skew hpaths hK hsub hsigma hΓ hinv κ hκ rayAtlasN
    (by simp [AnglesN]; omega) (by simp [RayDim,AnglesN,two_mul]) charts
  rw [ends] at hb'
  exact ⟨a,ha,hd,hb',eq⟩

private theorem ds_germ (a : E → E [×k]→L[ℝ] ℝ) {x : E} (h : τ =ᶠ[𝓝 x] σ) :
    Covariant.ds (leviFrame τ) a x = Covariant.ds (leviFrame σ) a x := by
  unfold Covariant.ds Covariant.nabla
  rw [(leviFrame_congr h).eq_of_nhds,
    show (leviFrame τ).σ x = (leviFrame σ).σ x from h.eq_of_nhds]

theorem tensor_local_potential
    (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible)
    (hf : ContDiffOn ℝ ∞ f U) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (pos : ∀ z : E × E, z.1 ∈ sphere (0:E) 1 → ‖z.2‖ = 1 →
      along (leviFrame σ) ballFunction z = 0 →
      0 < fderiv ℝ (along (leviFrame σ) ballFunction) z (geodesicField (leviFrame σ) z))
    (H : GlobalFlow (leviFrame σ) φ) (he : Escapes φ) (hn : ClosedNoConjugate φ)
    (hz : TensorZeroData φ f) : FramePotential σ f := by
  obtain ⟨r,hr,hU,heq⟩ := contract_ball ho hu
  have ht : ContDiff ℝ ∞ (σ ∘ r) := contDiff_iff_contDiffAt.mpr fun x =>
    (hσ.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  have hk : ContDiff ℝ ∞ (f ∘ r) := contDiff_iff_contDiffAt.mpr fun x =>
    (hf.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  have hτ (x : E) (hx : x ∈ closedBall (0:E) 1) : (σ ∘ r) =ᶠ[𝓝 x] σ :=
    (heq x hx).fun_comp σ
  have hff (x : E) (hx : x ∈ closedBall (0:E) 1) : (f ∘ r) x = f x :=
    congrArg f (heq x hx).eq_of_nhds
  have sym : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric ((f ∘ r) x) := by
    intro x hx
    rw [hff x (ball_subset_closedBall hx)]
    exact hs x hx
  have hz' : TensorZeroData φ (f ∘ r) := by
    intro z hx hv a b h
    refine Eq.trans (intervalIntegral.integral_congr ?_) (hz z hx hv a b h)
    intro t ht'
    rw [uIcc_of_le (h.1.trans h.2.1).le] at ht'
    exact congrArg (fun T => diag T (φ (t,z)).2) (hff _ (h.closed _ ht'))
  obtain ⟨a,ha,hd,hb,eq⟩ := tensor_global_potential dim ht (fun x => hinv _ (hU x)) hk sym
    (boundary_congr hτ pos) (flow_congr (fun x hx => (hτ x hx).symm) H) he hn hz'
  refine ⟨a,ha,hd,hb,?_⟩
  intro x hx
  have hx' := ball_subset_closedBall hx
  exact (hff x hx').symm.trans ((eq hx).trans (ds_germ a (hτ x hx')))

end
end OnePatch.Physical.Geometry.Contour
