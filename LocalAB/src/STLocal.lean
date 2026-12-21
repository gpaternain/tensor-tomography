import STDecomp
import PMThree
/-! A single smooth compact coefficient family valid for all sufficiently
small scales. Both collars are imposed before any scale or tube is chosen. -/
namespace OnePatch.Physical.Geometry.Contour
open Filter Function Module Real OnePatch.Angular.Calculus.Realization
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6400

open ProjectiveTerms

theorem local_spray_exists
    (A : (ℝ × Plane) → (ℝ × Plane) →L[ℝ] (ℝ × Plane) →L[ℝ] (ℝ × Plane))
    (hs : ContDiff ℝ ∞ A) :
    ∃ (ι : Type) (R : LocalSpray Plane ι),
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × Plane) × Plane), R.χ z.1 z.2 = 1) ∧
      ∀ᶠ z : ℝ × ((ℝ × Plane) × Plane) in 𝓝 0,
        let a := A (z.1 • z.2.1) (1,z.2.2) (1,z.2.2)
        R.g z.1 z.2.1 z.2.2 = z.1 • (a.2 - a.1 • z.2.2) ∧
        R.lower z.1 z.2.1 z.2.2 = z.1 * a.1 := by
  let β : ContDiffBump (0 : ℝ × (ℝ × Plane)) :=
    ⟨1/16,1/8,by norm_num,by norm_num⟩
  let χ : ContDiffBump (0 : ℝ × Plane) :=
    ⟨1/16,1/8,by norm_num,by norm_num⟩
  let f := fun (i : Term Plane) (z : ℝ × (ℝ × Plane)) =>
    extract i.2.2 (A (z.1 • z.2) (axis i.1) (axis i.2.1))
  have hf (i : Term Plane) : ContDiff ℝ ∞ (f i) :=
    (extract i.2.2).contDiff.comp
      (((hs.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_const).clm_apply
        contDiff_const)
  let R : LocalSpray Plane (Term Plane) := {
    terms := Finset.univ
    shape := fun i => shape i.1 i.2.1 i.2.2
    tail := fun i => tail i.2.2
    a := fun i ε y => β (ε,y) * f i (ε,y)
    cut := χ
    smooth := fun i => β.contDiff.mul (hf i)
    compact := fun i => β.hasCompactSupport.mul_right (f' := f i)
    collar := by
      intro i ε
      refine ⟨1/8,by norm_num,?_⟩
      intro y hy
      have h : β.rOut ≤ dist (ε,y) 0 := by
        rw [dist_zero_right]
        exact (le_of_lt hy).trans ((norm_fst_le y).trans (norm_snd_le (ε,y)))
      rw [β.zero_of_le_dist h,zero_mul]
    smoothCut := χ.contDiff
    compactCut := χ.hasCompactSupport
    collarCut := by
      refine ⟨1/8,by norm_num,?_⟩
      intro t ht q
      apply χ.zero_of_le_dist
      rw [dist_zero_right]
      exact (le_of_lt ht).trans (norm_fst_le (t,q)) }
  refine ⟨_,R,fun _ _ => ⟨χ.nonneg,χ.le_one⟩,?_,?_⟩
  · have h : Continuous (fun z : (ℝ × Plane) × Plane => (z.1.1,z.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    exact (h.tendsto 0).eventually χ.eventuallyEq_one
  · have h : Continuous (fun z : ℝ × ((ℝ × Plane) × Plane) => (z.1,z.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    filter_upwards [(h.tendsto 0).eventually β.eventuallyEq_one] with z hz
    change β (z.1,z.2.1) = 1 at hz
    have e := sum_terms (A (z.1 • z.2.1)) z.2.2 z.1
    constructor
    · simpa [LocalSpray.g, R, f, hz, Prod.snd_sum,project_apply] using congrArg Prod.snd e
    · simpa [LocalSpray.lower, R, f, hz, Prod.fst_sum,project_apply] using congrArg Prod.fst e

end
end OnePatch.Physical.Geometry.Contour
