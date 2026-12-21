import IRTimeShift
import SGInverse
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


variable {B : ℝ × (E × E) → ℝ} {r : ℝ × ℝ × ℝ}

private theorem right_transverse (hs : ContDiff ℝ ∞ B) (h : StrictZeros B z)
    (hr : Critical B z r) (hne : r.1 ≠ r.2.1) :
    normal B (r.2.1,z) ≠ 0 := by
  have ht : ContDiff ℝ ∞ (fun t => B (t,z)) := hs.comp (contDiff_id.prodMk contDiff_const)
  have hd : deriv (fun t => B (t,z)) = (fun t => normal B (t,z)) :=
    funext fun t => (deriv_normal hs t z).deriv
  rw [← (deriv_normal hs r.2.1 z).deriv]
  refine Valid.simple_right ht ?_ (hr.valid hs) hne
  rw [hd]
  intro t h₁ h₂
  rw [(deriv_normal (normal_smooth hs) t z).deriv]
  exact h t h₁ h₂

private theorem critical_coordinates [FiniteDimensional ℝ E] (hs : ContDiff ℝ ∞ B)
    (h : StrictZeros B z) (hr : Critical B z r) (hne : r.1 ≠ r.2.1) (R : ℝ) :
    ∃ f : E × E → ℝ × ℝ, ContDiff ℝ ∞ f ∧
      ∀ᶠ y in 𝓝 z, ∀ a b c, -R ≤ a → b ≤ R → Critical B y (a,b,c) → (a,b) = f y := by
  obtain ⟨θ,hθ,hθ'⟩ := scalar_inverse (Eventually.of_forall fun _ => hs.contDiffAt)
    (hr.transverse hs h hne)
  obtain ⟨ψ,hψ,hψ'⟩ := scalar_inverse (Eventually.of_forall fun _ => hs.contDiffAt)
    (right_transverse hs h hr hne)
  let P := fun (y : E × E) (s : ℝ × ℝ × ℝ) =>
    θ (B (s.1,y),y) = s.1 ∧ ψ (B (s.2.1,y),y) = s.2.1
  have hl : ∀ s, Critical B z s → ∀ᶠ x : (E × E) × ℝ × ℝ × ℝ in 𝓝 (z,s), P x.1 x.2 := by
    intro s hs'
    obtain ⟨h₁,h₂⟩ := hs'.pair hs h hr
    have hθ₀ : Tendsto (fun x : (E × E) × ℝ × ℝ × ℝ => (x.2.1,x.1)) (𝓝 (z,s))
        (𝓝 (r.1,z)) := by
      rw [← h₁]
      exact (continuous_snd.fst.prodMk continuous_fst).tendsto _
    have hψ₀ : Tendsto (fun x : (E × E) × ℝ × ℝ × ℝ => (x.2.2.1,x.1)) (𝓝 (z,s))
        (𝓝 (r.2.1,z)) := by
      rw [← h₂]
      exact (continuous_snd.snd.fst.prodMk continuous_fst).tendsto _
    exact (hθ₀.eventually hθ').and (hψ₀.eventually hψ')
  refine ⟨fun y => (θ (0,y),ψ (0,y)),(hθ.prodMk hψ).comp
    (contDiff_const.prodMk contDiff_id),?_⟩
  filter_upwards [critical_local (P := P) (R := R) hs hl] with y hy a b c ha hb hc
  have h₁ : θ (B (a,y),y) = a := (hy (a,b,c) ha hb hc).1
  have h₂ : ψ (B (b,y),y) = b := (hy (a,b,c) ha hb hc).2
  rw [show B (a,y) = 0 from hc.2.2.2.2.1] at h₁
  rw [show B (b,y) = 0 from hc.2.2.2.2.2.1] at h₂
  exact Prod.ext h₁.symm h₂.symm

/-- Smoothness holds on an ambient neighborhood, without restricting
the differential to the unit sphere. Only the central orbit is required
to have strict zeros. -/
theorem smooth_times [FiniteDimensional ℝ E]
    (hs : ContDiff ℝ ∞ φ) (hρ : ContDiff ℝ ∞ ρ)
    (h : StrictZeros (fun y => ρ (φ y).1) z)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r) (h₀ : ρ (φ (0,z)).1 < 0)
    (h₁ : 0 < ρ (φ (l,z)).1) (h₂ : 0 < ρ (φ (r,z)).1) :
    ContDiffAt ℝ ∞ (times φ ρ) z := by
  have hh := (segment_between hs.continuous hρ.continuous hl hr h₀ h₁ h₂).2.2
  obtain ⟨c,hc⟩ := hh.critical hs hρ
  obtain ⟨f,hf,hf'⟩ := critical_coordinates (hρ.comp hs.fst) h hc
    (hh.1.trans hh.2.1).ne (r-l)
  have ht (s : ℝ) : Continuous (fun y => ρ (φ (s,y)).1) :=
    hρ.continuous.comp (hs.continuous.comp (continuous_const.prodMk continuous_id)).fst
  refine hf.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf',(ht 0).continuousAt.eventually (gt_mem_nhds h₀),
    (ht l).continuousAt.eventually (lt_mem_nhds h₁),
    (ht r).continuousAt.eventually (lt_mem_nhds h₂)] with y hy hy₀ hy₁ hy₂
  obtain ⟨ha,hb,hab⟩ := segment_between hs.continuous hρ.continuous hl hr hy₀ hy₁ hy₂
  obtain ⟨d,hd⟩ := hab.critical hs hρ
  exact hy (times φ ρ y).1 (times φ ρ y).2 d ((show -(r-l) ≤ l by linarith).trans ha)
    (hb.trans (show r ≤ r-l by linarith)) hd

end
end OnePatch.Physical.Geometry.Contour.RayBall
