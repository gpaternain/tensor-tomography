import JetLineCell

/-! The fixed real cutoff keeps its shape. Only the imaginary slope
is rescaled, so every real derivative commutes with this pullback. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


variable {b : ℝ} {f : Coef (Phase V)} {v x : Phase V}
    {s : Form (Phase V) ι} {β : ι → Phase V}

def imagRescale (b : ℝ) : Phase V →L[ℝ] Phase V :=
  (ContinuousLinearMap.fst ℝ (Coord V) V).prod
    (b⁻¹ • ContinuousLinearMap.snd ℝ (Coord V) V)

def pullCut (b : ℝ) (f : Coef (Phase V)) : Coef (Phase V) :=
  ⟨f.val ∘ imagRescale b,(coeff_smooth f).comp (imagRescale (V := V) b).contDiff⟩

theorem realPull (b : ℝ) (hv : v.2 = 0) :
    dc v (pullCut b f) = pullCut b (dc v f) := by
  apply Subtype.ext
  funext p
  have hd := (diff_of_smooth (coeff_smooth f) _).hasFDerivAt.comp p
    (imagRescale b).hasFDerivAt
  change fderiv ℝ (f.val ∘ imagRescale b) p v = fderiv ℝ f.val (imagRescale b p) v
  rw [hd.fderiv,ContinuousLinearMap.comp_apply]
  have he : imagRescale b v = v := Prod.ext rfl (by simp [imagRescale,hv])
  rw [he]

theorem imagPull (b : ℝ) (hv : v.1 = 0) :
    dc v (pullCut b f) = ((b⁻¹:ℝ):ℂ) • pullCut b (dc v f) := by
  apply Subtype.ext
  funext p
  have hd := (diff_of_smooth (coeff_smooth f) _).hasFDerivAt.comp p
    (imagRescale b).hasFDerivAt
  change fderiv ℝ (f.val ∘ imagRescale b) p v = ((b⁻¹:ℝ):ℂ) * fderiv ℝ f.val (imagRescale b p) v
  rw [hd.fderiv,ContinuousLinearMap.comp_apply]
  have he : imagRescale b v = b⁻¹ • v := Prod.ext (by simp [imagRescale,hv]) rfl
  rw [he,map_smul,Complex.real_smul]

theorem realPull_iter (b : ℝ) (hv : v.2 = 0) (m : ℕ) :
    (dc v ^ m) (pullCut b f) = pullCut b ((dc v ^ m) f) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,realPull b hv]

theorem pullCut_region (hb : 0 < b) (c j : ℝ) :
    imagRescale b x ∈ omega V c 1 j ↔ x ∈ omega V c b j := by
  change (x.1 ∈ Q V (j*c) ∧ b⁻¹ • x.2 ∈ ball (0:V) (j*1)) ↔
    (x.1 ∈ Q V (j*c) ∧ x.2 ∈ ball (0:V) (j*b))
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg
    (inv_nonneg.mpr hb.le),mul_one,inv_mul_lt_iff₀ hb,mul_comm b]

structure RealAxes (s : Form (Phase V) ι) (β : ι → Phase V) : Prop where
  good : ∀ v ∈ tang s, Good v
  imag : ∀ j, (β j).1 = 0 ∧ ‖β j‖ ≤ 1

omit [Fintype ι] in
theorem realAxes_of_frame (hS : Good s.S)
    (hT : s.T = Boxes.radial V) (hU : ∀ i, s.U i = Boxes.slope (E i))
    (hY : s.Y = baseAxis 1 (0:V)) (hZ : ∀ i, s.Z i = baseAxis 0 (E i))
    (hE : ∀ i, ‖E i‖ ≤ 1) (hβ : ∀ i, β i = (0,E i)) : RealAxes s β := by
  constructor
  · rintro v (rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hS
    · rw [hT]; exact good_radial
    · rw [hY]; simp [Good,baseAxis,Prod.norm_def]
    · rw [hZ]; simp [Good,baseAxis,Prod.norm_def,hE i]
    · rw [hU]; exact good_slope (hE i)
  intro i
  rw [hβ]
  simp [Prod.norm_def,hE i]

omit [NormedSpace ℝ V] in
theorem good_norm (hv : Good v) : ‖v‖ ≤ 1 := by
  rw [Prod.norm_def,hv.1,norm_zero]
  exact max_le hv.2 zero_le_one

end
end OnePatch.Physical.Geometry.Contour
