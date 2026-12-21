import SGHalf
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function IVP intervalIntegral
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {f : ℝ × E → Y}

/-- The division by s at zero does not enlarge the support. -/
theorem next_support (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) : HasCompactSupport (next f) := by
  apply hk.mono'
  rintro ⟨s,y⟩
  rw [← not_imp_not,nmem_support]
  intro hn
  have hd := fderiv_of_not_mem_tsupport ℝ hn
  have hm : mean (normal (normal f)) (s,y) = 0 := by
    by_cases hs : s = 0
    · subst s
      have hn' : (0,y) ∉ tsupport (normal f) := fun h => hn
        (closure_minimal (s := support (normal f)) (t := tsupport f) (by
          intro z
          rw [← not_imp_not,nmem_support]
          intro hz
          simp [normal,fderiv_of_not_mem_tsupport ℝ hz]) (isClosed_tsupport f) h)
      have h0 : normal (normal f) (0,y) = 0 := by
        change (fderiv ℝ (normal f) (0,y)) (1,0) = _
        rw [fderiv_of_not_mem_tsupport ℝ hn']
        rfl
      simp [mean,h0]
    · have h0 : normal f (0,y) = 0 := by
        have h' := normal_odd hf he 0 y
        rw [neg_zero] at h'
        have h'' : (2:ℝ) • normal f (0,y) = 0 := by
          rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h'
        exact (smul_eq_zero.mp h'').resolve_left (by norm_num)
      have hi := normal_mean (normal_smooth hf) s y
      rw [h0,sub_zero,show normal f (s,y) = 0 by simp [normal,hd]] at hi
      exact (smul_eq_zero.mp hi).resolve_left hs
  simp [next,hm,hd]
  exact ContinuousLinearMap.ext fun _ => smul_zero _

end
end OnePatch.Physical.Geometry.Contour.Glancing
