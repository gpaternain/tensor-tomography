import RChartAcceleration
import PullbackGamma

/-! Real Christoffel components with the slot convention of SprayPoly. -/
namespace OnePatch.Physical.Geometry.Contour.NormalTail
open Concrete SprayPoly
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {Z ι : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def axis (E : ι → Z) : Slot ι → Space Z
  | .inl true => (1,0,0)
  | .inl false => (0,1,0)
  | .inr k => (0,0,E k)

variable [FiniteDimensional ℝ Z]

def component (e : Z →ₗ[ℝ] (ι → ℝ)) : Slot ι → Space Z →L[ℝ] ℝ
  | .inl true => ContinuousLinearMap.fst ℝ ℝ (ℝ × Z)
  | .inl false => (ContinuousLinearMap.fst ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z))
  | .inr k => ((LinearMap.proj k).comp e).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ ℝ Z).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)))

def symbols (A : Acceleration Z) (E : ι → Z) (e : Z →ₗ[ℝ] (ι → ℝ))
    (i k l : Slot ι) (x : Space Z) : ℝ :=
  -(component e i (A x (axis E k) (axis E l)))

variable {A : Acceleration Z} {E : ι → Z} {e : Z →ₗ[ℝ] (ι → ℝ)}

theorem smooth_symbols (hA : ContDiff ℝ ∞ A) (i k l : Slot ι) :
    ContDiff ℝ ∞ (symbols A E e i k l) :=
  ((component e i).contDiff.comp
    ((hA.clm_apply contDiff_const).clm_apply contDiff_const)).neg

theorem transverse (hz : ∀ u v, (A 0 u v).2 = 0) (i : ι) (k l : Slot ι) :
    symbols A E e (.inr i) k l 0 = 0 := by
  change -(e (A 0 (axis E k) (axis E l)).2.2 i) = 0
  rw [hz,Prod.snd_zero,map_zero]
  simp

theorem small (hz : ∀ u v, (A 0 u v).2 = 0) : Pullback.SmallAtOrigin (symbols A E e) :=
  fun i k l => transverse hz i (.inl k) (.inl l)

variable [Fintype ι]

theorem expand (hb : ∀ z : Z, ∑ k, e z k • E k = z) (u : Space Z) :
    ∑ k : Slot ι, component e k u • axis E k = u := by
  let j : Z →L[ℝ] Space Z := (ContinuousLinearMap.inr ℝ ℝ (ℝ × Z)).comp
    (ContinuousLinearMap.inr ℝ ℝ Z)
  have he : ∑ k, component e (.inr k) u • axis E (.inr k) = j u.2.2 := by
    have h := congrArg j (hb u.2.2)
    simp only [map_sum,map_smul] at h
    exact h
  simp only [Slot,Fintype.sum_sum_type,Fintype.sum_bool,he]
  change u.1 • ((1,0,0) : Space Z) + u.2.1 • ((0,1,0) : Space Z) + (0,0,u.2.2) = u
  simp

/-- Recover the acceleration itself, including the minus sign in SprayPoly.G. -/
theorem evaluate (hb : ∀ z : Z, ∑ k, e z k • E k = z)
    (i : Slot ι) (x u v : Space Z) :
    (∑ k, ∑ l, -(symbols A E e i k l x * component e k u * component e l v)) =
    component e i (A x u v) := by
  have ha (a b : Space Z) (hu : a = u) (hv : b = v) :
      component e i (A x u v) = component e i (A x a b) := by rw [hu,hv]
  rw [ha _ _ (expand hb u) (expand hb v)]
  simp only [map_sum, map_smul,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,symbols]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

end
end OnePatch.Physical.Geometry.Contour.NormalTail
