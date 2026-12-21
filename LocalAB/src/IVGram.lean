import IAPole
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth Gram–Schmidt orthogonalization for a family of metrics.
At each induction step, the vectors already constructed are Euclidean
orthogonal to every unused basis vector. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {A : E → E →L[ℝ] E →L[ℝ] ℝ}

private theorem smooth_unit (ha : ContDiffOn ℝ ∞ A U)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v)
    {d : E → E} (hd : ContDiffOn ℝ ∞ d U) (hn : ∀ x ∈ U, d x ≠ 0) :
    ∃ u : E → E, ContDiffOn ℝ ∞ u U ∧ (∀ x ∈ U, A x (u x) (u x) = 1) ∧
      ∀ x, ∃ a : ℝ, u x = a • d x := by
  let r := fun x => Real.sqrt (A x (d x) (d x))
  have hpos (x : E) (hx : x ∈ U) := hp x hx (d x) (hn x hx)
  have hnz (x : E) (hx : x ∈ U) : r x ≠ 0 := (Real.sqrt_pos.mpr (hpos x hx)).ne'
  have hr : ContDiffOn ℝ ∞ r U :=
    ((ha.clm_apply hd).clm_apply hd).sqrt (fun x hx => (hpos x hx).ne')
  refine ⟨fun x => (r x)⁻¹ • d x,(hr.inv hnz).smul hd,?_,fun x => ⟨_,rfl⟩⟩
  intro x hx
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  have he : r x * r x = A x (d x) (d x) := Real.mul_self_sqrt (hpos x hx).le
  rw [← he,inv_mul_cancel_left₀ (hnz x hx),inv_mul_cancel₀ (hnz x hx)]

variable [Fintype ι] [DecidableEq ι]

theorem smooth_gram (e : OrthonormalBasis ι ℝ E) (ha : ContDiffOn ℝ ∞ A U)
    (hs : ∀ x ∈ U, ∀ v w, A x v w = A x w v)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v) (s : Finset ι) :
    ∃ b : ι → E → E, (∀ i ∈ s, ContDiffOn ℝ ∞ (b i) U) ∧
      (∀ x ∈ U, ∀ i ∈ s, ∀ j ∈ s, A x (b i x) (b j x) = if i = j then 1 else 0) ∧
      ∀ x ∈ U, ∀ i ∈ s, ∀ j ∉ s, ⟪e j,b i x⟫ = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,by simp⟩
  | @insert m s hm ih =>
    obtain ⟨b,hb,ho,ht⟩ := ih
    let d := fun x => e m - ∑ i ∈ s, A x (b i x) (e m) • b i x
    have hd : ContDiffOn ℝ ∞ d U := by
      refine contDiffOn_const.sub (ContDiffOn.sum ?_)
      intro i hi
      exact ((ha.clm_apply (hb i hi)).clm_apply contDiffOn_const).smul (hb i hi)
    have he (x : E) (hx : x ∈ U) (j : ι) (hj : j ∉ s) :
        ⟪e j,d x⟫ = if j = m then 1 else 0 := by
      have hz : ∀ i ∈ s, ⟪e j,b i x⟫ = 0 := fun i hi => ht x hx i hi j hj
      simp only [d,inner_sub_right,inner_sum,real_inner_smul_right]
      rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi,mul_zero]),sub_zero]
      exact orthonormal_iff_ite.mp e.orthonormal j m
    have hn (x : E) (hx : x ∈ U) : d x ≠ 0 := by
      intro h
      have he' := he x hx m hm
      simp [h] at he'
    have hdperp (x : E) (hx : x ∈ U) (i : ι) (hi : i ∈ s) :
        A x (b i x) (d x) = 0 := by
      simp only [d,map_sub,map_sum,map_smul,smul_eq_mul]
      have hf : ∀ j ∈ s, A x (b i x) (b j x) = if i = j then 1 else 0 := ho x hx i hi
      rw [Finset.sum_eq_single_of_mem i hi]
      · rw [hf i hi,if_pos rfl,mul_one,sub_self]
      · intro j hj hji
        rw [hf j hj,if_neg (Ne.symm hji),mul_zero]
    obtain ⟨u,hu,huu,hdmu⟩ := smooth_unit ha hp hd hn
    have hperp (x : E) (hx : x ∈ U) (i : ι) (hi : i ∈ s) :
        A x (b i x) (u x) = 0 := by
      obtain ⟨a,ha'⟩ := hdmu x
      rw [ha',map_smul,hdperp x hx i hi,smul_zero]
    refine ⟨fun i => if i = m then u else b i,?_,?_,?_⟩
    · intro i hi
      dsimp only
      split
      · exact hu
      · exact hb i ((Finset.mem_insert.mp hi).resolve_left (by assumption))
    · intro x hx i hic j hjc
      rcases Finset.mem_insert.mp hic with rfl|hi <;> rcases Finset.mem_insert.mp hjc with rfl|hj
      · simp [huu x hx]
      · have hne : j ≠ i := fun h => hm (h ▸ hj)
        simp [hne,Ne.symm hne]
        rw [hs x hx,hperp x hx j hj]
      · have hne : i ≠ j := fun h => hm (h ▸ hi)
        simp [hne,hperp x hx i hi]
      · have hmi : i ≠ m := fun h => hm (h ▸ hi)
        have hmj : j ≠ m := fun h => hm (h ▸ hj)
        simp only [if_neg hmi,if_neg hmj,ho x hx i hi j hj]
    · intro x hx i hi j hj
      dsimp only
      have hj' : j ≠ m ∧ j ∉ s := by simpa only [Finset.mem_insert,not_or] using hj
      rcases Finset.mem_insert.mp hi with rfl|hi
      · obtain ⟨a,ha'⟩ := hdmu x
        rw [if_pos rfl,ha',real_inner_smul_right,he x hx j hj'.2,if_neg hj'.1,mul_zero]
      · have hmi : i ≠ m := fun h => hm (h ▸ hi)
        rw [if_neg hmi,ht x hx i hi j hj'.2]

end
end OnePatch.Physical.Geometry.Contour

