import RChartScalar

/-! Bounds independent of the choice of cell and the slope scale. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Recenter Boxes Concrete Set Metric MeasureTheory
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a c σ : ℝ} {E : ι → V} {e : V →ₗ[ℝ] (ι → ℝ)}

omit [NormedSpace ℝ V] in
theorem radius (hc : c ≤ 1/200) : ∀ x ∈ omega V c c 8, ‖x‖ ≤ 2 := by
  intro x hx
  have hb : ‖x.2‖ < 8*c := mem_ball_zero_iff.mp hx.2
  obtain ⟨hs,hy,hz,hu,hr⟩ := (mem_Q _ _).mp hx.1
  have hr' : |x.1.2.2.2.2| ≤ 2 := by
    obtain ⟨hl,hu'⟩ := abs_lt.mp hr
    exact abs_le.mpr ⟨by linarith only [hc,hl],by linarith only [hc,hu']⟩
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs]
  exact ⟨⟨by linarith only [hc,hs],by linarith only [hc,hy],by linarith only [hc,hz],
    by linarith only [hc,hu],hr'⟩,by linarith only [hc,hb]⟩

omit [NormedSpace ℝ V] in
theorem centre (i : Index V a) (hσ : 0 < σ) (hσ' : σ ≤ 1)
    (h : 2*a < σ^2) :
    ‖i.val.2.1‖ ≤ σ ∧ ‖i.val.2.2.1‖ ≤ σ ∧ ‖i.val.2.2.2.1‖ ≤ σ ∧
      ‖depth a i.val‖ ≤ σ := by
  have hs := i.property.start
  have hp := i.property.pos
  have hd := NormalTail.depth_upper i
  have h₁ : -a ≤ i.val.1 := by linarith only [hp,hd,hs]
  have ht : ‖depth a i.val‖ ≤ σ := by
    rw [Real.norm_eq_abs,abs_of_pos hp]
    nlinarith only [h,hd,hσ,hσ']
  refine ⟨?_,?_,?_,ht⟩
  all_goals
    apply le_of_sq_le_sq _ hσ.le
    unfold depth at hp
    try rw [Real.norm_eq_abs,sq_abs]
    linarith only [hp,h,h₁,sq_nonneg i.val.2.1,sq_nonneg ‖i.val.2.2.1‖,
      sq_nonneg ‖i.val.2.2.2.1‖]

theorem s_le (x : Phase V) : ‖S x‖ ≤ ‖x‖ :=
  (norm_fst_le x.1).trans (norm_fst_le x)

theorem y_le (x : Phase V) : ‖Y x‖ ≤ ‖x‖ :=
  ((norm_fst_le x.1.2).trans (norm_snd_le x.1)).trans (norm_fst_le x)

theorem r_le (x : Phase V) : ‖R x‖ ≤ ‖x‖ :=
  ((((norm_snd_le x.1.2.2.2).trans (norm_snd_le x.1.2.2)).trans
    (norm_snd_le x.1.2)).trans (norm_snd_le x.1)).trans (norm_fst_le x)

variable [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]

theorem Ortho.z_le (o : Ortho E e) (k : ι) (x : Phase V) : ‖Z e k x‖ ≤ ‖x‖ :=
  (o.contract _ k).trans ((((norm_fst_le x.1.2.2).trans
    (norm_snd_le x.1.2)).trans (norm_snd_le x.1)).trans (norm_fst_le x))

theorem Ortho.u_le (o : Ortho E e) (k : ι) (x : Phase V) : ‖U e k x‖ ≤ ‖x‖ :=
  (o.contract _ k).trans (((((norm_fst_le x.1.2.2.2).trans (norm_snd_le x.1.2.2)).trans
    (norm_snd_le x.1.2)).trans (norm_snd_le x.1)).trans (norm_fst_le x))

theorem Ortho.b_le (o : Ortho E e) (k : ι) (x : Phase V) : ‖B e k x‖ ≤ ‖x‖ :=
  (o.contract _ k).trans (norm_snd_le x)

end
end OnePatch.Physical.Geometry.Contour.BoxFrame
