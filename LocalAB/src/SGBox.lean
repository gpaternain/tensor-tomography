import SGBoxIntegral

/-! The endpoint conditions are entirely geometric. The smooth flow
is evaluated only between the marked phase point and the specified
endpoint. The signed times at a glancing chord are smooth functions
of opposite square roots. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 725000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

def EvenExtension (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] : Prop :=
  ∀ f : ℝ × A → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ g : ℝ × A → ℝ, ContDiff ℝ ∞ g ∧ ∀ t y, 0 ≤ t →
      g (t,y) = (f (Real.sqrt t,y) + f (-Real.sqrt t,y)) / 2

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : Ray.Family E Q} {f : E → RankTwo.Tensor E} {O : Set E}

/-- Relative times are measured from the point z, so time zero means z.
Only original rays actually passing through z enter the conditions. -/
def Boxes (γ : Ray.Family E Q) (O : Set E) : Prop :=
  ∀ x ∈ closure O, ∀ v : Vel E,
  ∃ φ : ℝ × (E × E) → E × E, ContDiff ℝ ∞ φ ∧
    ((∃ d : E × E → ℝ, ∀ᶠ z in 𝓝 (x,v.val),
        ContDiffAt ℝ ∞ d z ∧ ∀ q, ∀ t ∈ Icc 0 (γ.len q), rayPoint γ q t = z →
          (d z = -t ∨ d z = γ.len q - t) ∧
          ∀ s ∈ uIcc 0 (d z), φ (s,z) = rayPoint γ q (s+t)) ∨
     (∃ (r : E × E → ℝ) (θ : ℝ × (E × E) → ℝ),
        r (x,v.val) = 0 ∧ ContDiff ℝ ∞ θ ∧ ∀ᶠ z in 𝓝 (x,v.val),
        ContDiffAt ℝ ∞ r z ∧ ∀ q, ∀ t ∈ Icc 0 (γ.len q), rayPoint γ q t = z →
          0 ≤ r z ∧ θ (-Real.sqrt (r z),z) = -t ∧ θ (Real.sqrt (r z),z) = γ.len q - t ∧
          ∀ s ∈ Icc (-t) (γ.len q - t), φ (s,z) = rayPoint γ q (s+t)))

theorem Boxes.local_primitive [FiniteDimensional ℝ E] (h : Boxes γ O)
    (he : EvenExtension (E × E)) (hf : ContDiff ℝ ∞ f)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hz : ray γ (Ray.eval f) = 0) :
    LocalPrimitive γ (Ray.eval f) O := by
  intro x hx v
  obtain ⟨φ,hφ,hn|hg⟩ := h x hx v
  · obtain ⟨d,hd⟩ := hn
    refine ⟨fun z => -integrate f φ (d z,z),?_⟩
    filter_upwards [hd] with z hdz
    refine ⟨((integrate_smooth hf hφ).contDiffAt.comp z
      (hdz.1.prodMk contDiffAt_id)).neg,?_⟩
    intro q t ht hzt
    obtain ⟨hd',hs⟩ := hdz.2 q t ht hzt
    exact endpoint_value hc hz hd' hs
  obtain ⟨r,θ,hr,hθ,hg⟩ := hg
  let p := (x,v.val)
  let b : ContDiffBump ((0:ℝ),p) := ⟨1,2,one_pos,by norm_num⟩
  let V := fun y => -integrate f φ (θ y,y.2)
  have hV : ContDiff ℝ ∞ V :=
    ((integrate_smooth hf hφ).comp (hθ.prodMk contDiff_snd)).neg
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
    exact endpoint_value hc hz (Or.inr hp) fun s hs =>
      hflow s (uIcc_subset_Icc h₀ (hp.symm ▸ right_mem_Icc.mpr (h₀.1.trans h₀.2)) hs)
  have h₂ : V (-Real.sqrt (r z),z) = ∫ s in (0:ℝ)..t, Ray.eval f (γ.path q s) := by
    exact endpoint_value hc hz (Or.inl hm) fun s hs =>
      hflow s (uIcc_subset_Icc h₀ (hm.symm ▸ left_mem_Icc.mpr (h₀.1.trans h₀.2)) hs)
  change b (Real.sqrt (r z),z) = 1 at hb₁
  change b (-Real.sqrt (r z),z) = 1 at hb₂
  rw [eq _ _ hrz,Pi.mul_apply,Pi.mul_apply,hb₁,hb₂,one_mul,one_mul,h₁,h₂]
  ring

end
end OnePatch.Physical.Geometry.Contour.Glancing
