import IRRoot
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

def radial (r : ℝ) (x : E) : ℝ := ‖x‖ ^ 2 - r ^ 2

omit [InnerProductSpace ℝ E] in
theorem radial_neg {r : ℝ} (hr : 0 < r) (x : E) : radial r x < 0 ↔ x ∈ ball (0:E) r := by
  rw [mem_ball,dist_zero_right,radial]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

omit [InnerProductSpace ℝ E] in
theorem radial_le {r : ℝ} (hr : 0 < r) (x : E) : radial r x ≤ 0 ↔ x ∈ closedBall (0:E) r := by
  rw [mem_closedBall,dist_zero_right,radial]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

/-- The same finite escape bound works simultaneously for both time
directions on a whole interval of radii containing one. -/
theorem collar_bound [FiniteDimensional ℝ E] (hc : Continuous φ) (he : Escapes φ) :
    ∃ R : ℝ, ∀ᶠ r in 𝓝 (1:ℝ), ∀ z : E × E, z.1 ∈ closedBall (0:E) r → ‖z.2‖ = 1 →
      ∃ a b : ℝ, -R ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ R ∧
        r < ‖(φ (a,z)).1‖ ∧ r < ‖(φ (b,z)).1‖ := by
  obtain ⟨R,hR⟩ := escape_bound hc he
  let K := closedBall (0:E) 2 ×ˢ sphere (0:E) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let P := fun (r : ℝ) (z : E × E) => ‖z.1‖ ≤ r →
    ∃ a b : ℝ, -R ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ R ∧
      r < ‖(φ (a,z)).1‖ ∧ r < ‖(φ (b,z)).1‖
  have loc : ∀ z ∈ K, ∀ᶠ y : ℝ × E × E in 𝓝 ((1:ℝ),z), P y.1 y.2 := by
    intro z hz
    by_cases h : ‖z.1‖ ≤ 1
    · have hu := hz.2
      rw [mem_sphere,dist_zero_right] at hu
      obtain ⟨a,b,ha,ha',hb',hb,h₁,h₂⟩ := hR z
        (by rw [mem_closedBall,dist_zero_right]; exact h) hu
      have cont (t : ℝ) : Continuous (fun y : ℝ × E × E => ‖(φ (t,y.2)).1‖) :=
        (hc.comp (continuous_const.prodMk continuous_snd)).fst.norm
      filter_upwards [continuous_fst.continuousAt.eventually_lt (cont a).continuousAt h₁,
        continuous_fst.continuousAt.eventually_lt (cont b).continuousAt h₂] with y hy hy' _
      exact ⟨a,b,ha,ha',hb',hb,hy,hy'⟩
    · have h' : ∀ᶠ y : ℝ × E × E in 𝓝 ((1:ℝ),z), y.1 < ‖y.2.1‖ :=
        continuous_fst.continuousAt.eventually_lt continuous_snd.fst.norm.continuousAt
          (lt_of_not_ge h)
      filter_upwards [h'] with y hy hy'
      exact False.elim (not_le_of_gt hy hy')
  refine ⟨R,?_⟩
  filter_upwards [hk.eventually_forall_of_forall_eventually (P := P) loc,
    gt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with r hr hr' z hz hu
  exact hr z ⟨closedBall_subset_closedBall (le_of_lt hr') hz,
    by rw [mem_sphere,dist_zero_right]; exact hu⟩ (by rwa [mem_closedBall,dist_zero_right] at hz)


end
end OnePatch.Physical.Geometry.Contour.RayBall
