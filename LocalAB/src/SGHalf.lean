import SGEven
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function IVP intervalIntegral
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]


def squareRoot (z : ℝ × E) := (√z.1,z.2)
def half (E : Type) : Set (ℝ × E) := Ici (0:ℝ) ×ˢ univ

variable {f : ℝ × E → Y}

theorem derivative_pos (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (z : ℝ × E) (hz : 0 < z.1) :
    HasFDerivAt (f ∘ squareRoot) (next f (squareRoot z)) z := by
  have h := ((hf.differentiable (by simp)) (squareRoot z)).hasFDerivAt.comp z
    ((hasFDerivAt_fst.sqrt hz.ne').prodMk hasFDerivAt_snd)
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  let s := √z.1
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have h0 : normal f (0,z.2) = 0 := by
    have h' := normal_odd hf he 0 z.2
    rw [neg_zero] at h'
    have h'' : (2:ℝ) • normal f (0,z.2) = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h'
    exact (smul_eq_zero.mp h'').resolve_left (by norm_num)
  have hm := normal_mean (normal_smooth hf) s z.2
  rw [h0,sub_zero] at hm
  change fderiv ℝ f (s,z.2) ((1 / (2*s)) * u,v) =
    u • ((1/2:ℝ) • mean (normal (normal f)) (s,z.2)) + fderiv ℝ f (s,z.2) (0,v)
  have hx : ((1 / (2*s)) * u,v) = ((1 / (2*s)) * u) • ((1:ℝ),(0:E)) + (0,v) := by
    simp
  rw [hx,map_add,map_smul]
  change ((1 / (2*s)) * u) • normal f (s,z.2) + _ = _
  rw [← hm,smul_smul,smul_smul]
  have heq : 1 / (2*s) * u * s = u * (1/2) := by field_simp; ring
  rw [heq]

omit [NormedSpace ℝ E] in
theorem root_continuous : Continuous (squareRoot (E := E)) :=
  continuous_fst.sqrt.prodMk continuous_snd

theorem derivative_half (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (z : ℝ × E) :
    HasFDerivWithinAt (f ∘ squareRoot) (next f (squareRoot z)) (half E) z := by
  let O : Set (ℝ × E) := Ioi (0:ℝ) ×ˢ univ
  have ho : IsOpen O := isOpen_Ioi.prod isOpen_univ
  have hc : Convex ℝ O := (convex_Ioi (0:ℝ)).prod convex_univ
  have hO : closure O = half E := by simp [O,closure_prod_eq,half]
  rw [← hO]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun w hw => (derivative_pos hf he w hw.1).differentiableAt.differentiableWithinAt)
    hc ho (fun _ _ => (hf.continuous.comp root_continuous).continuousWithinAt) ?_
  refine (((next_smooth hf).continuous.comp root_continuous).continuousWithinAt
    (s := O) (x := z)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (derivative_pos hf he w hw.1).fderiv.symm

/-- Parameter-dependent smoothness up to the glancing locus. -/
theorem even_sqrt (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E => f (√z.1,z.2)) (Ici (0:ℝ) ×ˢ univ) := by
  change ContDiffOn ℝ ∞ (f ∘ squareRoot) (half E)
  rw [contDiffOn_infty]
  intro n
  induction n generalizing Y with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (hf.continuous.comp root_continuous).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro x hx
    rw [insert_eq_of_mem hx]
    exact ⟨half E,self_mem_nhdsWithin,by simp,(next f) ∘ squareRoot,
      fun y _ => derivative_half hf he y,ih (next_smooth hf) (next_even hf he)⟩

end
end OnePatch.Physical.Geometry.Contour.Glancing
