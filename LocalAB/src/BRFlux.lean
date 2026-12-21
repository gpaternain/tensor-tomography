import Solenoidal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The strong divergence equation in an orthonormal frame. The first
index is contracted with the coordinate volume density and the frame,
while the connection in the second index acts on the output vector. -/
namespace OnePatch.RankTwo
open Set MeasureTheory Filter Topology Ray
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E Q ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {d : E → ℝ} {f : E → Tensor E} {g : Frame E} {a : E → Form E} {O : Set E}

/-- Ordinary coordinate divergence with respect to a constant orthonormal basis. -/
def coordDiv (F : E → E) (x : E) : ℝ :=
  ∑ i, ⟪e i, fderiv ℝ F x (e i)⟫

def column (d : E → ℝ) (g : Frame E) (f : E → Tensor E) (j : ι) (x : E) : E :=
  ∑ i, (d x * pair (f x) (e i) (e j)) • g.σ x (e i)

/-- The pointwise equation for the divergence after multiplication by the
volume density. No integration against test forms enters the definition. -/
def Solenoidal (d : E → ℝ) (g : Frame E) (f : E → Tensor E) (O : Set E) : Prop :=
  ∀ x ∈ O, (∑ j, coordDiv e (column e d g f j) x • e j) +
    ∑ j, ∑ i, (d x * pair (f x) (e i) (e j)) • g.Γ x (e i) (e j) = 0

def flux (d : E → ℝ) (g : Frame E) (f : E → Tensor E) (a : E → Form E) (x : E) : E :=
  ∑ j, a x (e j) • column e d g f j x

theorem smooth_pair (hf : ContDiff ℝ ∞ f) (v w : E) :
    ContDiff ℝ ∞ (fun x => pair (f x) v w) := by
  letI := Projection.finite (E := E) 2 ℝ
  let P : Tensor E →ₗ[ℝ] ℝ :=
    { toFun := fun A => pair A v w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact P.toContinuousLinearMap.contDiff.comp hf

theorem smooth_column (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (j : ι) : ContDiff ℝ ∞ (column e d g f j) := by
  unfold column
  exact ContDiff.sum fun i _ => (hd.mul (smooth_pair hf _ _)).smul
    (hσ.clm_apply contDiff_const)

theorem smooth_flux (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (flux e d g f a) := by
  unfold flux
  exact ContDiff.sum fun j _ => (ha.clm_apply contDiff_const).smul
    (smooth_column e hd hf hσ j)

omit [FiniteDimensional ℝ E] in
theorem coordDiv_sum (F : ι → E → E) (x : E) (h : ∀ j, DifferentiableAt ℝ (F j) x) :
    coordDiv e (fun y => ∑ j, F j y) x = ∑ j, coordDiv e (F j) x := by
  unfold coordDiv
  rw [fderiv_sum (fun j _ => h j)]
  simp only [ContinuousLinearMap.sum_apply,inner_sum]
  exact Finset.sum_comm

omit [FiniteDimensional ℝ E] in
theorem coordDiv_smul {b : E → ℝ} {F : E → E} {x : E}
    (hb : DifferentiableAt ℝ b x) (hF : DifferentiableAt ℝ F x) :
    coordDiv e (fun y => b y • F y) x = b x * coordDiv e F x + fderiv ℝ b x (F x) := by
  unfold coordDiv
  have he := congrArg (fderiv ℝ b x) (e.sum_repr' (F x))
  rw [map_sum] at he
  simp only [map_smul, smul_eq_mul] at he
  rw [fderiv_smul hb hF]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [← he]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end
end OnePatch.RankTwo
