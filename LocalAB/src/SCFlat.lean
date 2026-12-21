import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Two auxiliary facts for confining the normalized primitive to the
closed manifold. The jet condition refers to any smooth representative
of the remainder, so it needs no assumption on tangent cones. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s U : Set E}

private theorem derivative_indicator (hU : IsOpen U) (hs : IsClosed s)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U, x ∈ s → s ∉ 𝓝 x → ∀ j, iteratedFDeriv ℝ j f x = 0)
    (x : E) (hx : x ∈ U) :
    HasFDerivAt (s.indicator f) (s.indicator (fderiv ℝ f) x) x := by
  by_cases h : x ∈ s
  · rw [indicator_of_mem h]
    have hd := ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasFDerivWithinAt (s.indicator f) (fderiv ℝ f x) s x :=
      hd.hasFDerivWithinAt.congr' (fun _ hy => indicator_of_mem hy _) h
    by_cases hne : s ∈ 𝓝 x
    · exact hd'.hasFDerivAt hne
    have h₀ : f x = 0 := norm_eq_zero.mp (by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),hz x hx h hne,norm_zero])
    have h₁ : fderiv ℝ f x = 0 := norm_eq_zero.mp (by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ),norm_iteratedFDeriv_fderiv,
        hz x hx h hne,norm_zero])
    rw [h₁] at hd' ⊢
    have hzero : HasFDerivWithinAt (s.indicator f) (0 : E →L[ℝ] F) sᶜ x :=
      (hasFDerivWithinAt_const (0 : F) x sᶜ).congr
        (fun _ hy => indicator_of_not_mem hy _) (by rw [indicator_of_mem h, h₀])
    exact (hd'.union hzero).hasFDerivAt (by simp)
  rw [indicator_of_not_mem h]
  exact ((hasFDerivWithinAt_const (0 : F) x sᶜ).congr'
    (fun _ hy => indicator_of_not_mem hy _) h).hasFDerivAt (hs.isOpen_compl.mem_nhds h)

theorem smooth_indicator_of_flat (hU : IsOpen U) (hs : IsClosed s)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (hz : ∀ x ∈ U, x ∈ s → s ∉ 𝓝 x → ∀ j, iteratedFDeriv ℝ j f x = 0) :
    ContDiffOn ℝ ∞ (s.indicator f) U := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (derivative_indicator hU hs hf hz x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hU]
    have h := derivative_indicator hU hs hf hz
    have hd := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2
    refine ⟨fun x hx => (h x hx).differentiableAt.differentiableWithinAt,by simp,
      (ih hd ?_).congr (fun x hx => (h x hx).fderiv)⟩
    intro x hx h hne j
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv,hz x hx h hne,norm_zero]

theorem separating_cutoff [FiniteDimensional ℝ E] (hs : IsClosed s)
    {K : Set E} (hK : s ⊆ interior K) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ x ∈ s, b x = 1) ∧ (∀ x ∉ K, b x = 0) := by
  obtain ⟨f,hf,df,hf'⟩ := (isOpen_interior (s := K)).exists_smooth_support_eq
  obtain ⟨g,hg,dg,hg'⟩ := hs.isOpen_compl.exists_smooth_support_eq
  have hn (x : E) : f x + g x ≠ 0 := by
    have h₁ := (hf' (mem_range_self x)).1
    have h₂ := (hg' (mem_range_self x)).1
    by_cases hx : x ∈ s
    · have h : f x ≠ 0 := mem_support.mp (hf.symm ▸ hK hx)
      exact (add_pos_of_pos_of_nonneg (h₁.lt_of_ne h.symm) h₂).ne'
    · have h : g x ≠ 0 := mem_support.mp (by rw [hg]; exact hx)
      exact (add_pos_of_nonneg_of_pos h₁ (h₂.lt_of_ne h.symm)).ne'
  refine ⟨fun x => f x / (f x + g x), df.div (df.add dg) hn,?_,?_⟩
  · intro x hx
    have hz : g x = 0 := by
      by_contra h
      have hg' : x ∈ support g := h
      rw [hg] at hg'
      exact hg' hx
    dsimp only
    have h := hn x
    rw [hz,add_zero] at h ⊢
    exact div_self h
  · intro x hx
    have hz : f x = 0 := by
      by_contra h
      have hf' : x ∈ support f := h
      rw [hf] at hf'
      exact hx (interior_subset hf')
    dsimp only
    rw [hz,zero_div]

end
end OnePatch.Physical.Geometry.Contour
