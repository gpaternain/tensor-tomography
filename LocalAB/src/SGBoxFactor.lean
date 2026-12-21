import SGMean

/-! The exact quadratic factor of a function around a critical
time. The two applications of Hadamard division keep all parameters. -/
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6400

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : ℝ × A → ℝ}

omit [NormedAddCommGroup A] [NormedSpace ℝ A] in
private theorem mean_zero {G : ℝ × A → ℝ} (x : A) : mean G (0,x) = G (0,x) := by
  simp [mean]

theorem deriv_normal (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : A) :
    HasDerivAt (fun r => F (r,x)) (normal F (t,x)) t :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

private theorem normal_mean_at_zero (hf : ContDiff ℝ ∞ F) (x : A) :
    2 * normal (mean (normal F)) (0,x) = normal (normal F) (0,x) := by
  let m := mean (normal F)
  have hm : ContDiff ℝ ∞ m := mean_smooth (normal_smooth hf)
  have h (t : ℝ) : normal F (t,x) = m (t,x) + t * normal m (t,x) := by
    have d := ((hasDerivAt_id' t).mul (deriv_normal hm t x)).unique
      (((deriv_normal hf t x).sub_const (F (0,x))).congr_of_eventuallyEq
        (Eventually.of_forall fun r => normal_mean hf r x))
    rw [one_mul] at d
    exact d.symm
  have d := ((deriv_normal hm 0 x).add
    ((hasDerivAt_id' 0).mul (deriv_normal (normal_smooth hm) 0 x))).unique
    ((deriv_normal (normal_smooth hf) 0 x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (h t).symm))
  rw [one_mul,zero_mul,add_zero,← two_mul] at d
  exact d

theorem quadratic_factor (hf : ContDiff ℝ ∞ F) {p : A}
    (hp : 0 < normal (normal F) (0,p)) :
    ∃ R : ℝ × A → ℝ, ContDiff ℝ ∞ R ∧ 0 < R (0,p) ∧
      ∀ t x, normal F (0,x) = 0 → F (t,x) = F (0,x) + t^2 * R (t,x) := by
  let m := mean (normal F)
  have hm : ContDiff ℝ ∞ m := mean_smooth (normal_smooth hf)
  refine ⟨mean (normal m),mean_smooth (normal_smooth hm),?_,?_⟩
  · rw [mean_zero]
    have h := normal_mean_at_zero hf p
    change 2 * normal m (0,p) = _ at h
    linarith
  · intro t x hx
    have h : t * m (t,x) = F (t,x) - F (0,x) := normal_mean hf t x
    have h' : t * mean (normal m) (t,x) = m (t,x) - m (0,x) := normal_mean hm t x
    have hz : m (0,x) = 0 := (mean_zero x).trans hx
    rw [hz,sub_zero] at h'
    rw [sq,mul_assoc,h',h]
    ring

theorem shift_normal (hf : ContDiff ℝ ∞ F) {c : A → ℝ}
    (hc : ContDiff ℝ ∞ c) (z : ℝ × A) :
    normal (fun y : ℝ × A => F (y.1 + c y.2,y.2)) z =
      normal F (z.1 + c z.2,z.2) := by
  let G := fun y : ℝ × A => F (y.1 + c y.2,y.2)
  have hg : ContDiff ℝ ∞ G :=
    hf.comp ((contDiff_fst.add (hc.comp contDiff_snd)).prodMk contDiff_snd)
  have hd := (deriv_normal hf (z.1 + c z.2) z.2).scomp z.1
    ((hasDerivAt_id' z.1).add_const (c z.2))
  rw [one_smul] at hd
  exact (deriv_normal hg z.1 z.2).unique hd

end
end OnePatch.Physical.Geometry.Contour.Glancing
