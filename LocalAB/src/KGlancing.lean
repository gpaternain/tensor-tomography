import SGBox
import KSubtract

/-! Integrate the tensor source on an ambient smooth flow. Time
is measured from the current point and may have either sign. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} {O : Set E} {γ : Ray.Family E Q} {f : E → E [×k]→L[ℝ] ℝ}

def tensor_integrate (f : E → E [×k]→L[ℝ] ℝ) (φ : ℝ × (E × E) → E × E) (p : ℝ × (E × E)) :=
  ∫ t in (0:ℝ)..p.1, diag (f (φ (t,p.2)).1) (φ (t,p.2)).2

theorem tensor_integrate_smooth (hf : ContDiff ℝ ∞ f)
    {φ : ℝ × (E × E) → E × E} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (tensor_integrate f φ) := by
  let F := fun p : ℝ × (E × E) => diag (f (φ p).1) (φ p).2
  have hF : ContDiff ℝ ∞ F := (VelocityChart.tensor_diagonal_smooth hf).comp hφ
  have he : tensor_integrate f φ = fun p => p.1 • mean F p := by
    funext p
    change _ = p.1 • (∫ t in (0:ℝ)..1, F (p.1*t,p.2))
    rw [intervalIntegral.smul_integral_comp_mul_left (fun s => F (s,p.2)),mul_zero,mul_one]
    rfl
  rw [he]
  exact contDiff_fst.smul (mean_smooth hF)

/-- Both endpoints give the same value for the primitive when the
integral on the full chord vanishes. -/
theorem tensor_endpoint_value (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hz : ray γ (Ray.eval f) = 0)
    {φ : ℝ × (E × E) → E × E} {z : E × E} {q : Q} {t d : ℝ}
    (hd : d = -t ∨ d = γ.len q - t)
    (hφ : ∀ s ∈ uIcc 0 d, φ (s,z) = rayPoint γ q (s+t)) :
    -tensor_integrate f φ (d,z) = ∫ r in (0:ℝ)..t, Ray.eval f (γ.path q r) := by
  let F := fun r => Ray.eval f (γ.path q r)
  have he : tensor_integrate f φ (d,z) = ∫ r in t..(d+t), F r := by
    change (∫ s in (0:ℝ)..d, diag (f (φ (s,z)).1) (φ (s,z)).2) = _
    have eq := intervalIntegral.integral_comp_add_right F (a := 0) (b := d) t
    rw [zero_add] at eq
    rw [← eq]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [hφ s hs]
    rfl
  rw [he]
  have hi (a b : ℝ) : IntervalIntegrable F MeasureTheory.volume a b :=
    (hc q).intervalIntegrable a b
  have h := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (d+t))
  have h0 : (∫ r in (0:ℝ)..(d+t), F r) = 0 := by
    rcases hd with rfl|rfl
    · rw [neg_add_cancel,intervalIntegral.integral_same]
    · rw [sub_add_cancel]
      exact congrFun hz q
  rw [h0] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

theorem Boxes.tensor_local_primitive [FiniteDimensional ℝ E] (h : Boxes γ O)
    (he : EvenExtension (E × E)) (hf : ContDiff ℝ ∞ f)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hz : ray γ (Ray.eval f) = 0) :
    LocalPrimitive γ (Ray.eval f) O := by
  intro x hx v
  obtain ⟨φ,hφ,hn|hg⟩ := h x hx v
  · obtain ⟨d,hd⟩ := hn
    refine ⟨fun z => -tensor_integrate f φ (d z,z),?_⟩
    filter_upwards [hd] with z hdz
    refine ⟨((tensor_integrate_smooth hf hφ).contDiffAt.comp z
      (hdz.1.prodMk contDiffAt_id)).neg,?_⟩
    intro q t ht hzt
    obtain ⟨hd',hs⟩ := hdz.2 q t ht hzt
    exact tensor_endpoint_value hc hz hd' hs
  obtain ⟨r,θ,hr,hθ,hg⟩ := hg
  let p := (x,v.val)
  let b : ContDiffBump ((0:ℝ),p) := ⟨1,2,one_pos,by norm_num⟩
  let V := fun y => -tensor_integrate f φ (θ y,y.2)
  have hV : ContDiff ℝ ∞ V :=
    ((tensor_integrate_smooth hf hφ).comp (hθ.prodMk contDiff_snd)).neg
  obtain ⟨g,dg,eq⟩ := he ((b : ℝ × (E × E) → ℝ) * V) (b.contDiff.mul hV) b.hasCompactSupport.mul_right
  have ht : Tendsto (fun z => Real.sqrt (r z)) (𝓝 p) (𝓝 0) := by
    have hh := hg.self_of_nhds.1.continuousAt.sqrt.tendsto
    rw [hr,Real.sqrt_zero] at hh
    exact hh
  have ht' : Tendsto (fun z => -Real.sqrt (r z)) (𝓝 p) (𝓝 0) :=
    by simpa only [neg_zero] using ht.neg
  refine ⟨fun z => g (r z,z),?_⟩
  filter_upwards [hg,(ht.prodMk_nhds tendsto_id).eventually b.eventuallyEq_one,
    (ht'.prodMk_nhds tendsto_id).eventually b.eventuallyEq_one] with z hz' hb₁ hb₂
  refine ⟨dg.contDiffAt.comp z (hz'.1.prodMk contDiffAt_id),?_⟩
  intro q t hqt hzt
  obtain ⟨hrz,hm,hp,hflow⟩ := hz'.2 q t hqt hzt
  have h₀ : (0:ℝ) ∈ Icc (-t) (γ.len q - t) := ⟨neg_nonpos.mpr hqt.1,sub_nonneg.mpr hqt.2⟩
  have h₁ : V (Real.sqrt (r z),z) = ∫ s in (0:ℝ)..t, Ray.eval f (γ.path q s) := by
    exact tensor_endpoint_value hc hz (Or.inr hp) fun s hs =>
      hflow s (uIcc_subset_Icc h₀ (hp.symm ▸ right_mem_Icc.mpr (h₀.1.trans h₀.2)) hs)
  have h₂ : V (-Real.sqrt (r z),z) = ∫ s in (0:ℝ)..t, Ray.eval f (γ.path q s) := by
    exact tensor_endpoint_value hc hz (Or.inl hm) fun s hs =>
      hflow s (uIcc_subset_Icc h₀ (hm.symm ▸ left_mem_Icc.mpr (h₀.1.trans h₀.2)) hs)
  change b (Real.sqrt (r z),z) = 1 at hb₁
  change b (-Real.sqrt (r z),z) = 1 at hb₂
  rw [eq _ _ hrz,Pi.mul_apply,Pi.mul_apply,hb₁,hb₂,one_mul,one_mul,h₁,h₂]
  ring

end
end OnePatch.Physical.Geometry.Contour.Glancing
