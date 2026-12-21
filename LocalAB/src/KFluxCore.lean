import BRFlux
import AllRanks

/-! Divergence in a frame at arbitrary rank. Weight the column carrying
the differentiated index by the volume density. The remaining indices
contribute one connection term each. -/
namespace OnePatch.AllRanks
open Set MeasureTheory Filter Topology
open OnePatch.RankTwo (Frame coordDiv coordDiv_smul)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6500

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {k : ℕ} {d : E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ} {g : Frame E}
    {a : E → E [×k]→L[ℝ] ℝ} {O : Set E}

def column (d : E → ℝ) (g : Frame E) (f : E → E [×(k+1)]→L[ℝ] ℝ)
    (j : Fin k → ι) (x : E) : E :=
  ∑ i, (d x * f x (Fin.cons (e i) (e ∘ j))) • g.σ x (e i)

/-- Pointwise divergence, paired at x with an arbitrary covariant
k-tensor. No test field or derivatives of the test tensor are involved. -/
def Solenoidal (d : E → ℝ) (g : Frame E) (f : E → E [×(k+1)]→L[ℝ] ℝ) (O : Set E) : Prop :=
  ∀ x ∈ O, ∀ B : E [×k]→L[ℝ] ℝ,
    (∑ j, coordDiv e (column e d g f j) x * B (e ∘ j)) +
      (∑ j, ∑ i, d x * f x (Fin.cons (e i) (e ∘ j)) *
        ∑ r, B (Function.update (e ∘ j) r (g.Γ x (e i) (e (j r))))) = 0

def flux (d : E → ℝ) (g : Frame E) (f : E → E [×(k+1)]→L[ℝ] ℝ)
    (a : E → E [×k]→L[ℝ] ℝ) (x : E) : E :=
  ∑ j, a x (e ∘ j) • column e d g f j x

theorem smooth_component (ha : ContDiff ℝ ∞ a) (v : Fin k → E) :
    ContDiff ℝ ∞ (fun x => a x v) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v).contDiff.comp ha

theorem component_deriv {x : E} (ha : DifferentiableAt ℝ a x) (v : Fin k → E) (w : E) :
    fderiv ℝ (fun y => a y v) x w = (fderiv ℝ a x w) v := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ v
  change fderiv ℝ (L ∘ a) x w = _
  rw [(L.hasFDerivAt.comp x ha.hasFDerivAt).fderiv]
  rfl

theorem smooth_column (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (j : Fin k → ι) : ContDiff ℝ ∞ (column e d g f j) := by
  unfold column
  exact ContDiff.sum fun i _ => (hd.mul (smooth_component hf _)).smul
    (hσ.clm_apply contDiff_const)

theorem smooth_flux (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (flux e d g f a) := by
  unfold flux
  exact ContDiff.sum fun j _ => (smooth_component ha _).smul (smooth_column e hd hf hσ j)

theorem coordDiv_sum {J : Type} [Fintype J] (F : J → E → E) (x : E)
    (h : ∀ j, DifferentiableAt ℝ (F j) x) :
    coordDiv e (fun y => ∑ j, F j y) x = ∑ j, coordDiv e (F j) x := by
  unfold coordDiv
  rw [fderiv_sum (fun j _ => h j)]
  simp only [ContinuousLinearMap.sum_apply,inner_sum]
  exact Finset.sum_comm

theorem flux_formula [FiniteDimensional ℝ E] (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f)
    (hσ : ContDiff ℝ ∞ g.σ) (ha : ContDiff ℝ ∞ a)
    (sol : Solenoidal e d g f O) {x : E} (hx : x ∈ O) :
    coordDiv e (flux e d g f a) x =
      d x * ∑ j : Fin k → ι, ∑ i, f x (Fin.cons (e i) (e ∘ j)) *
        Covariant.nabla g a x (Fin.cons (e i) (e ∘ j)) := by
  have da := ha.differentiable (by simp) x
  have dc (j : Fin k → ι) := (smooth_column e hd hf hσ j).differentiable (by simp) x
  have de (j : Fin k → ι) := (smooth_component ha (e ∘ j)).differentiable (by simp) x
  have com (j : Fin k → ι) :
      coordDiv e (fun y => a y (e ∘ j) • column e d g f j y) x =
        coordDiv e (column e d g f j) x * a x (e ∘ j) +
          ∑ i, (d x * f x (Fin.cons (e i) (e ∘ j))) *
            (fderiv ℝ a x (g.σ x (e i))) (e ∘ j) := by
    rw [coordDiv_smul e (de j) (dc j), mul_comm, component_deriv da]
    congr 1
    simp only [column,map_sum,map_smul,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousMultilinearMap.sum_apply,
      ContinuousMultilinearMap.smul_apply,smul_eq_mul]
  unfold flux
  rw [coordDiv_sum e (fun j y => a y (e ∘ j) • column e d g f j y) x
    (fun j => (de j).smul (dc j))]
  simp only [com,Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_left (sol x hx (a x)),neg_add_eq_sub]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [Covariant.formula, Fin.cons_zero, Fin.tail_cons]
  simp only [Function.comp_apply,mul_sub,← mul_assoc,Finset.mul_sum]

end
end OnePatch.AllRanks
