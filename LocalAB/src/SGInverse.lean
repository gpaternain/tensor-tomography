import SGMean
import SmoothGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {D : ℝ × A → ℝ} {p : ℝ × A}

private theorem block_equiv (hd : ContDiffAt ℝ ∞ D p) (hn : normal D p ≠ 0) :
    ∃ B : (ℝ × A) ≃L[ℝ] ℝ × A, HasFDerivAt (fun z => (D z,z.2))
      (B : (ℝ × A) →L[ℝ] ℝ × A) p := by
  let L := (fderiv ℝ D p).prod (ContinuousLinearMap.snd ℝ ℝ A)
  have hj : Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change (fderiv ℝ D p z,z.2) = (0,0) at hz
    have he : z = z.1 • ((1:ℝ),(0:A)) := by
      ext <;> simp [show z.2 = 0 from congrArg Prod.snd hz]
    have ha : fderiv ℝ D p z = 0 := congrArg Prod.fst hz
    rw [he,map_smul] at ha
    rw [he,(smul_eq_zero.mp ha).resolve_right hn,zero_smul]
  let B := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hj⟩).toContinuousLinearEquiv
  exact ⟨B,(hd.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd⟩

theorem scalar_inverse_both (hd : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ D z) (hn : normal D p ≠ 0) :
    ∃ θ : ℝ × A → ℝ, ContDiff ℝ ∞ θ ∧ (∀ᶠ z in 𝓝 p, θ (D z,z.2) = z.1) ∧
      ∀ᶠ y in 𝓝 (D p,p.2), D (θ y,y.2) = y.1 := by
  letI : CompleteSpace A := FiniteDimensional.complete ℝ A
  let F := fun z : ℝ × A => (D z,z.2)
  have hF : ContDiffAt ℝ ∞ F p := hd.self_of_nhds.prodMk contDiffAt_snd
  have hN : ContinuousAt (normal D) p :=
    ((hd.self_of_nhds.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := ((1:ℝ),(0:A))))).continuousAt
  obtain ⟨B,hB⟩ := block_equiv hd.self_of_nhds hn
  have h := hF.hasStrictFDerivAt' hB (by simp)
  let G := h.localInverse F B p
  have ht : Tendsto G (𝓝 (F p)) (𝓝 p) := h.localInverse_tendsto
  have hl : ∀ᶠ z in 𝓝 p, G (F z) = z := h.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (F p), F (G y) = y := h.eventually_right_inverse
  have hs : ∀ᶠ y in 𝓝 (F p), ContDiffAt ℝ ∞ G y := by
    filter_upwards [ht.eventually hd,ht.eventually (hN.eventually_ne hn),hr,
      ht.eventually hl.eventually_nhds] with y hy hn' hr' hl'
    obtain ⟨B',hB'⟩ := block_equiv hy hn'
    have hf : ContDiffAt ℝ ∞ F (G y) := hy.prodMk contDiffAt_snd
    have h₁ := hf.to_localInverse hB' (by simp)
    have h₂ := (hf.hasStrictFDerivAt' hB' (by simp)).localInverse_unique (g := G) hl'
    rw [hr'] at h₁ h₂
    exact h₁.congr_of_eventuallyEq h₂
  obtain ⟨H,hH,he⟩ := smooth_germ hs
  refine ⟨fun z => (H z).1,hH.fst,?_,?_⟩
  · filter_upwards [hl,hF.continuousAt.tendsto.eventually he] with z hz he'
    exact congrArg Prod.fst (he'.symm.trans hz)
  · filter_upwards [hr,he] with y hy he'
    change (D (G y),(G y).2) = y at hy
    have e := congrArg Prod.snd hy
    change (G y).2 = y.2 at e
    rw [← he',← e]
    have e' := congrArg Prod.fst hy
    exact e'

theorem scalar_inverse (hd : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ D z) (hn : normal D p ≠ 0) :
    ∃ θ : ℝ × A → ℝ, ContDiff ℝ ∞ θ ∧ ∀ᶠ z in 𝓝 p, θ (D z,z.2) = z.1 := by
  obtain ⟨θ,hθ,hl,_⟩ := scalar_inverse_both hd hn
  exact ⟨θ,hθ,hl⟩

end
end OnePatch.Physical.Geometry.Contour.Glancing
