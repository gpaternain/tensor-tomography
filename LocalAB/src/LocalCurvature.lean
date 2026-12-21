import PhysicalRows

/-! The phase only needs to be pluriharmonic in the slope variables
where the test functions live. No holomorphic continuation across the
boundary of the cell is involved. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Complex Perturbation
noncomputable section
attribute [local instance] realSpace

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X}
  {Ω : Set X} [DecidableEq ι] (a : Coordinates ι (mult μ Ω))

def PluriOn (a : Coordinates ι (mult μ Ω)) (φ : Coef X) : Prop :=
  ∀ k j, vanishesOn Ω ((a.bar k).d ((a.hol j).d φ))

theorem curvature_on [Fintype ι] {φ : Coef X} (hf : PluriOn a φ)
    {δ A : ℂ} (hd : δ ≠ 0) (ha : A ≠ 0)
    (h q : ℂ) (k j : ι) (x : Test μ Ω) :
    a.D h A (a.weight q δ A φ) k (a.Ds h A (a.weight q δ A φ) j x) -
      a.Ds h A (a.weight q δ A φ) j (a.D h A (a.weight q δ A φ) k x) =
      if k = j then (h * q / (δ ^ 2 * A)) • x else 0 := by
  rw [a.mixed_hessian, Coordinates.weight, map_add, map_smul, map_add, map_smul,
    map_add, zero_mult (hf k j), zero_add, a.hessian_betaSq]
  by_cases he : k = j
  · simp only [if_pos he, map_smul, map_one, LinearMap.smul_apply,
      Module.End.one_apply, smul_smul]
    congr 1
    field_simp
    ring
  · simp [he]

theorem real_curvature_on [Fintype ι] {φ : Coef X} (hf : PluriOn a φ)
    {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A) (h q : ℝ) (k j : ι) (x : Test μ Ω) :
    let W := a.weight q δ A φ
    let F := fun i => (a.D h A W i).restrictScalars ℝ
    let G := fun i => (a.Ds h A W i).restrictScalars ℝ
    F k (G j x) - G j (F k x) = if k = j then (h * q / (δ ^ 2 * A)) • x else 0 := by
  have hδ : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd.ne'
  have hA : (A : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  dsimp only [LinearMap.restrictScalars_apply]
  rw [curvature_on a hf hδ hA]
  split
  · rw [← ofReal_mul, ← ofReal_pow, ← ofReal_mul, ← ofReal_div]
    exact algebraMap_smul ℂ (h * q / (δ ^ 2 * A)) x
  · rfl

end
end OnePatch.Physical
