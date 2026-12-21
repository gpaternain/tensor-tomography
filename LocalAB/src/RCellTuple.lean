import JetLineBaseCR
import TraceCell

/-! The unpenalized tuple as a fixed bounded complex linear combination
of the field, the Y derivative, and the transverse derivatives. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


def packJets (ι : Type*) [Fintype ι] (δ h : ℝ) :
    (ℂ × ℂ × (ι → ℂ)) →L[ℂ] Data ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => trio δ p.1 ((-Complex.I * (h:ℂ)) * p.2.1)
      (fun i => (-Complex.I * (h:ℂ)) * p.2.2 i)
    map_add' := by
      intro x y
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · rfl
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · exact mul_add _ x.2.1 y.2.1
      apply (WithLp.equiv 2 _).injective
      funext i
      change (δ:ℂ) * ((-Complex.I * (h:ℂ)) * (x.2.2 i + y.2.2 i)) = _
      rw [mul_add,mul_add]
      rfl
    map_smul' := by
      intro z x
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · rfl
      apply (WithLp.equiv 2 _).injective
      apply Prod.ext
      · exact mul_left_comm _ z x.2.1
      apply (WithLp.equiv 2 _).injective
      funext i
      change (δ:ℂ) * ((-Complex.I * (h:ℂ)) * (z * x.2.2 i)) = _
      rw [mul_left_comm _ z,mul_left_comm _ z]
      rfl }

theorem jets_smooth (Y : Phase V) (Z : ι → Phase V) (k : Coef (Phase V)) :
    ContDiff ℝ ∞ (jets δ h Y Z k) := by
  have hk := coeff_smooth k
  have hd : ContDiff ℝ ∞ (fun p => fun j => partialD (Z j) k.val p) :=
    contDiff_pi.mpr (fun j => partial_smooth hk _)
  exact ((packJets ι δ h).restrictScalars ℝ).contDiff.comp
    (hk.prodMk ((partial_smooth hk Y).prodMk hd))

variable {p : Phase V} {u : V} {k : Coef (Phase V)}

theorem vertical_complex {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] {f : Phase V → H}
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℂ (fun z => f (verticalShift u z p)) 0 ↔
      fderiv ℝ f p (0,u) = Complex.I • fderiv ℝ f p (Boxes.slope u) := by
  let A : ℂ →L[ℝ] Phase V := Complex.reCLM.smulRight (Boxes.slope u) +
    Complex.imCLM.smulRight (0,u)
  have eq : (fun z => verticalShift u z p) = fun z => p + A z := by
    funext z
    simp [verticalShift,A,Boxes.slope,Boxes.shift]
    exact Prod.ext (Prod.ext (by simp) (Prod.ext (by simp)
      (Prod.ext (by simp) (Prod.ext rfl (by simp))))) rfl
  have ez : verticalShift u 0 p = p := by
    simpa only [map_zero,add_zero] using congrFun eq 0
  have hs : HasFDerivAt (fun z => verticalShift u z p) A 0 := by
    rw [eq]
    exact A.hasFDerivAt.const_add _
  have hf' : DifferentiableAt ℝ f (verticalShift u 0 p) := ez.symm ▸ hf
  have hd := hf'.hasFDerivAt.comp (0:ℂ) hs
  rw [ez] at hd
  constructor
  · intro h
    have e := hd.unique (h.hasFDerivAt.restrictScalars ℝ)
    have e₁ := DFunLike.congr_fun e 1
    have e₂ := DFunLike.congr_fun e Complex.I
    have ea : A 1 = Boxes.slope u := by simp [A]
    have eb : A Complex.I = (0,u) := by simp [A]
    simp only [ContinuousLinearMap.comp_apply,ea,eb] at e₁ e₂
    rw [e₁,e₂]
    change fderiv ℂ _ 0 Complex.I = Complex.I • fderiv ℂ _ 0 1
    rw [← map_smul,smul_eq_mul,mul_one]
  intro he
  suffices hh : HasDerivAt (fun z => f (verticalShift u z p))
      (fderiv ℝ f p (Boxes.slope u)) 0 from hh.differentiableAt
  rw [hasDerivAt_iff_hasFDerivAt]
  apply hasFDerivAt_of_restrictScalars ℝ hd
  apply ContinuousLinearMap.ext
  intro z
  change z • fderiv ℝ f p (Boxes.slope u) =
    fderiv ℝ f p (z.re • Boxes.slope u + z.im • ((0,u) : Phase V))
  have co (t : ℝ) (y : H) : (t:ℂ) • y = t • y := by
    rw [show (t:ℂ) = t • (1:ℂ) by simp [Complex.real_smul],smul_assoc,one_smul]
  rw [map_add,map_smul,map_smul,he,← co,← co,smul_smul,← add_smul,Complex.re_add_im]

theorem jets_vertical {Y : Phase V} {Z : ι → Phase V}
    (h₀ : partialD (0,u) k.val p = Complex.I * partialD (Boxes.slope u) k.val p)
    (hy : partialD (0,u) (partialD Y k.val) p =
      Complex.I * partialD (Boxes.slope u) (partialD Y k.val) p)
    (hz : ∀ j, partialD (0,u) (partialD (Z j) k.val) p =
      Complex.I * partialD (Boxes.slope u) (partialD (Z j) k.val) p) :
    DifferentiableAt ℂ (fun z => jets δ h Y Z k (verticalShift u z p)) 0 := by
  have hk := coeff_smooth k
  have h₁ := (vertical_complex (u := u) (hk.differentiable (by simp) p)).mpr h₀
  have h₂ := (vertical_complex (u := u)
    ((partial_smooth hk Y).differentiable (by simp) p)).mpr hy
  have h₃ : DifferentiableAt ℂ
      (fun z => fun j => partialD (Z j) k.val (verticalShift u z p)) 0 :=
    differentiableAt_pi.mpr (fun j => (vertical_complex (u := u)
      ((partial_smooth hk (Z j)).differentiable (by simp) p)).mpr (hz j))
  exact (packJets ι δ h).differentiableAt.comp 0 (h₁.prodMk (h₂.prodMk h₃))

end
end OnePatch.Physical.Geometry.Contour
