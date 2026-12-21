import Curvature
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The coefficient algebra and the invariant domain are built from actual
functions on a real normed space. The domain has the support condition
tsupport f ⊆ Ω. Coefficients need only be bounded on Ω for the multiplier
estimates. The measure is retained as an index for the inner product. -/
namespace OnePatch.Concrete
open Set MeasureTheory Curvature
open scoped ContDiff InnerProductSpace ComplexConjugate
noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def smooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Subalgebra ℂ (X → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' z := show ContDiff ℝ ∞ (fun _ : X => z) from contDiff_const
  add_mem' {a b} ha hb := by
    change ContDiff ℝ ∞ a at ha
    change ContDiff ℝ ∞ b at hb
    exact ha.add hb
  mul_mem' {a b} ha hb := by
    change ContDiff ℝ ∞ a at ha
    change ContDiff ℝ ∞ b at hb
    exact ha.mul hb

abbrev Coef (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := ↥(smooth X)

theorem coeff_smooth (a : Coef X) : ContDiff ℝ ∞ (a : X → ℂ) := a.property

theorem diff_of_smooth {f : X → ℂ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

def partialD (v : X) (f : X → ℂ) (x : X) := fderiv ℝ f x v

theorem partial_smooth {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (v : X) :
    ContDiff ℝ ∞ (partialD v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partial_support (f : X → ℂ) (v : X) :
    tsupport (partialD v f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra h
  exact hx (by simp [partialD, fderiv_of_not_mem_tsupport ℝ h])

theorem partial_add {f g : X → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : X) :
    partialD v (f + g) = partialD v f + partialD v g := by
  funext x
  change fderiv ℝ (fun y => f y + g y) x v = _
  rw [fderiv_add (diff_of_smooth hf x) (diff_of_smooth hg x)]
  rfl

theorem partial_smul {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (v : X) (z : ℂ) :
    partialD v (z • f) = z • partialD v f := by
  funext x
  change fderiv ℝ (fun y => z • f y) x v = _
  rw [fderiv_const_smul (diff_of_smooth hf x)]
  rfl

theorem partial_mul {f g : X → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : X) :
    partialD v (f * g) = partialD v f * g + f * partialD v g := by
  funext x
  change fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v
  rw [fderiv_mul (diff_of_smooth hf x) (diff_of_smooth hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem second {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (u v x : X) :
    partialD u (partialD v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have hf' := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have hd := hf'.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  change fderiv ℝ (fun y => fderiv ℝ f y v) x u = _
  rw [hd.fderiv]
  simp

theorem interchange {f : X → ℂ} (hf : ContDiff ℝ ∞ f) (u v : X) :
    partialD u (partialD v f) = partialD v (partialD u f) := by
  funext x
  rw [second hf,second hf]
  have hf' := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  exact second_derivative_symmetric (fun y => (diff_of_smooth hf y).hasFDerivAt)
    hf'.hasFDerivAt u v

def dc (v : X) : Module.End ℂ (Coef X) where
  toFun a := ⟨partialD v a.val, partial_smooth (coeff_smooth a) v⟩
  map_add' a b := Subtype.ext (partial_add (coeff_smooth a) (coeff_smooth b) v)
  map_smul' z a := Subtype.ext (partial_smul (coeff_smooth a) v z)

def weight (L : ℝ) (φ : Coef X) : Coef X :=
  ⟨fun x => Complex.exp (-(L : ℂ) * φ.val x),
    (contDiff_const.mul (coeff_smooth φ)).cexp⟩

theorem dc_weight (L : ℝ) (φ : Coef X) (v : X) :
    dc v (weight L φ) = -(L : ℂ) • (dc v φ * weight L φ) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => Complex.exp (-(L : ℂ) * φ.val y)) x v =
    -(L : ℂ) * (fderiv ℝ φ.val x v * Complex.exp (-(L : ℂ) * φ.val x))
  have he := ((diff_of_smooth (coeff_smooth φ) x).hasFDerivAt.const_mul (-(L:ℂ))).cexp
  rw [he.fderiv]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

variable [MeasurableSpace X]

def tests (_μ : Measure X) (Ω : Set X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  zero_mem' := by
    refine ⟨contDiff_const, ?_, ?_⟩ <;> simp [HasCompactSupport,tsupport]
  add_mem' {f g} hf hg :=
    ⟨ContDiff.add hf.1 hg.1, hf.2.1.add hg.2.1, tsupport_add.trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' z f hf :=
    ⟨(contDiff_const (𝕜 := ℝ) (c := z)).mul hf.1, HasCompactSupport.smul_left (f := fun _ => z) hf.2.1,
      (tsupport_smul_subset_right (fun _ => z) f).trans hf.2.2⟩

abbrev Test (μ : Measure X) (Ω : Set X) := ↥(tests μ Ω)

variable {μ : Measure X} {Ω : Set X}

theorem regular (u : Test μ Ω) : ContDiff ℝ ∞ u.val := u.property.1
theorem compact (u : Test μ Ω) : HasCompactSupport u.val := u.property.2.1
theorem inside (u : Test μ Ω) : tsupport u.val ⊆ Ω := u.property.2.2

def dt (μ : Measure X) (Ω : Set X) (v : X) : Module.End ℂ (Test μ Ω) where
  toFun u := ⟨partialD v u.val, partial_smooth (regular u) v,
    (compact u).fderiv_apply ℝ v, (partial_support _ v).trans (inside u)⟩
  map_add' u w := Subtype.ext (partial_add (regular u) (regular w) v)
  map_smul' z u := Subtype.ext (partial_smul (regular u) v z)

def mulTest (μ : Measure X) (Ω : Set X) (a : Coef X) : Module.End ℂ (Test μ Ω) where
  toFun u := ⟨a.val * u.val, (coeff_smooth a).mul (regular u), (compact u).mul_left,
    tsupport_mul_subset_right.trans (inside u)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

def mult (μ : Measure X) (Ω : Set X) : Coef X →ₐ[ℂ] Module.End ℂ (Test μ Ω) where
  toFun := mulTest μ Ω
  map_zero' := LinearMap.ext fun u => Subtype.ext (zero_mul u.val)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_mul _ _ _)
  map_one' := LinearMap.ext fun u => Subtype.ext (one_mul u.val)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_assoc _ _ _)
  commutes' _ := LinearMap.ext fun _ => rfl

def coord (μ : Measure X) (Ω : Set X) (v : X) : Diff (mult μ Ω) where
  op := dt μ Ω v
  d := dc v
  product a b := Subtype.ext (partial_mul (coeff_smooth a) (coeff_smooth b) v)
  leibniz a u := Subtype.ext (partial_mul (coeff_smooth a) (regular u) v)

theorem compatible (μ : Measure X) (Ω : Set X) (u v : X) :
    (coord μ Ω u).compatible (coord μ Ω v) :=
  ⟨fun a => Subtype.ext (interchange (coeff_smooth a) u v),
    fun w => Subtype.ext (interchange (regular w) u v)⟩

end
end OnePatch.Concrete
