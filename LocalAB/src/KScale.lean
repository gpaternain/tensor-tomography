import KTensor
import NSSpray

/-! Projective rescaling for tensors of arbitrary rank. Multiplying the
zeroth order term by m − 1 leaves every slope trajectory unchanged. The
new spray is fixed before choosing a sufficiently small scale. -/
namespace OnePatch.Angular.Calculus.Realization.LocalSpray
open Function
open scoped ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

private def multiplier (c : ℝ) : TailShape E → ℝ
  | .unit => c
  | .slope _ => 1

/-- Change just the coefficient of the zeroth order term. -/
def scaleLower (R : LocalSpray E ι) (c : ℝ) : LocalSpray E ι :=
  { R with
    a := fun i ε y => multiplier c (R.tail i) * R.a i ε y
    smooth := fun i => contDiff_const.mul (R.smooth i)
    compact := fun i => (R.compact i).mul_left (f := fun _ => multiplier c (R.tail i))
    collar := by
      intro i ε
      obtain ⟨r,hr,h⟩ := R.collar i ε
      exact ⟨r,hr,fun y hy => by rw [h y hy,mul_zero]⟩ }

variable [FiniteDimensional ℝ E] (R : LocalSpray E ι) (c ε : ℝ)

theorem scaleLower_field (z : (ℝ × E) × E) :
    (R.scaleLower c).field ε z = R.field ε z := by
  refine Prod.ext rfl (Finset.sum_congr rfl ?_)
  intro i _
  simp only [scaleLower]
  cases R.tail i <;> simp [multiplier,TailShape.u]

theorem scaleLower_lower (y : ℝ × E) (q : E) :
    (R.scaleLower c).lower ε y q = c * R.lower ε y q := by
  rw [lower,lower,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [scaleLower]
  cases R.tail i <;> simp [multiplier,TailShape.r]
  ring

end
end OnePatch.Angular.Calculus.Realization.LocalSpray

namespace OnePatch.Physical.Geometry.Contour.SprayPatchND
open Set Filter Topology Metric Function Module Real
open OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry OnePatch.Midpoint
open OnePatch.Angular.Calculus.Realization
open SprayPatch (dir field speed)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The normalized endpoint data have degree at most m − 1. For m = 0
the hypothesis permits constant values and in particular zero data. -/
def tensorEnd (m : ℕ) (F : Space Z → ℝ × Z → ℂ) (z : Space Z × (ℝ × Z)) : Prop :=
  ∃ T : Space Z [×(m-1)]→L[ℝ] ℂ, ∀ᶠ q in 𝓝 z.2, F z.1 q = T (fun _ => dir q)

/-- The scalar factor is a real subtraction, also for m = 0. -/
def tensorPDE (m : ℕ) (A : Acceleration Z) (F : Space Z → ℝ × Z → ℂ)
    (f : Space Z → Space Z [×m]→L[ℝ] ℂ) (z : Space Z × (ℝ × Z)) : Prop :=
  fderiv ℝ (uncurry F) z (field A z) + ((((m:ℝ)-1) * speed A z : ℝ) : ℂ) * F z.1 z.2 =
    f z.1 (fun _ => dir z.2)

theorem tensor_spray_exists (m : ℕ) (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (A : Acceleration Z)
    (hs : ContDiff ℝ ∞ A) :
    ∃ (ι : Type) (R : LocalSpray (SlopeSpace n) ι),
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᶠ z : ℝ × ((ℝ × SlopeSpace n) × SlopeSpace n) in 𝓝 0,
        R.χ z.2.1 z.2.2 = 1 ∧
        scale J z.1 (R.field z.1 z.2) = z.1 • field A (scale J z.1 z.2) ∧
        R.lower z.1 z.2.1 z.2.2 = z.1 * (((m:ℝ)-1) * speed A (scale J z.1 z.2)) := by
  obtain ⟨ι,R,hχ,h⟩ := scaled_spray_exists J A hs
  refine ⟨ι,R.scaleLower ((m:ℝ)-1),hχ,?_⟩
  filter_upwards [h] with z hz
  rw [LocalSpray.scaleLower_field,LocalSpray.scaleLower_lower,hz.2.2,mul_left_comm]
  exact ⟨hz.1,hz.2.1,rfl⟩

variable {F : Space Z → ℝ × Z → ℂ} {A : Acceleration Z}
    {ι : Type} {R : LocalSpray (SlopeSpace n) ι}
    {ε : ℝ} {z : (ℝ × SlopeSpace n) × SlopeSpace n}

theorem scaled_tensor_end (m : ℕ) (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n))
    (h : tensorEnd m F (scale J ε z)) :
    PolynomialSlope m (curry (uncurry F ∘ scale J ε)) z.1 z.2 := by
  obtain ⟨T,hT⟩ := h
  let C := (0 : SlopeSpace n →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  let L := (ContactChart.reorder Z).symm.toContinuousLinearMap.comp C
  refine PolynomialSlope.tensor (Nat.sub_le m 1) (0,1,0) L T ?_
  filter_upwards [(J.symm.continuous.tendsto z.2).eventually hT] with q hq
  have ei : (0,1,0) + L q = dir (J.symm q) := by
    change ((0,1,0) : Space Z) + ((J.symm q).1,0,(J.symm q).2) = _
    simp [dir]
  rw [ei]
  exact hq

private theorem tensor_drift {u : (ℝ × SlopeSpace n) × SlopeSpace n → ℂ}
    (hu : DifferentiableAt ℝ u z) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε) (curry u) z.1 z.2 =
    fderiv ℝ u z (R.field ε z) + (R.lower ε z.1 z.2 : ℂ) * u z := by
  obtain ⟨y,q⟩ := z
  have hd := hu.hasFDerivAt
  have hy := hd.comp (f := fun t : ℝ × SlopeSpace n => (t,q)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const q y))
  have hq := hd.comp (f := fun t : SlopeSpace n => (y,t)) q
    ((hasFDerivAt_const (𝕜 := ℝ) y q).prodMk (hasFDerivAt_id q))
  have e : R.field ε (y,q) = ((1,q),0) + ((0 : ℝ × SlopeSpace n),R.g ε y q) := by
    simp [LocalSpray.field]
  rw [driftSource,Complex.ofReal_one,one_mul,← add_assoc,e,map_add]
  change fderiv ℝ (u ∘ (fun t : ℝ × SlopeSpace n => (t,q))) y (1,q) +
    fderiv ℝ (u ∘ (fun t : SlopeSpace n => (y,t))) q (R.g ε y q) + _ = _
  rw [hy.fderiv,hq.fderiv]
  rfl

private theorem scaled_tensor_pde (m : ℕ) {f : Space Z → Space Z [×m]→L[ℝ] ℂ}
    (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n))
    (he : scale J ε (R.field ε z) = ε • field A (scale J ε z))
    (hl : R.lower ε z.1 z.2 = ε * (((m:ℝ)-1) * speed A (scale J ε z)))
    (hd : ContDiffAt ℝ ∞ (uncurry F) (scale J ε z)) (hp : tensorPDE m A F f (scale J ε z)) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε)) z.1 z.2 =
    ε • f (scale J ε z).1 (fun _ => dir (scale J ε z).2) := by
  have hF := hd.differentiableAt (by simp)
  have hs := (scale J ε).differentiableAt (x := z)
  unfold tensorPDE at hp
  rw [tensor_drift (hF.comp z hs),fderiv_comp z hF hs,(scale J ε).fderiv,
    ContinuousLinearMap.comp_apply,he,hl,map_smul,← hp,smul_add,Complex.ofReal_mul,mul_assoc]
  rfl

theorem scaled_tensor_source (m : ℕ) {f : Space Z → Space Z [×m]→L[ℝ] ℂ}
    (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n))
    (h : ∀ᶠ w in 𝓝 z,
      scale J ε (R.field ε w) = ε • field A (scale J ε w) ∧
      R.lower ε w.1 w.2 = ε * (((m:ℝ)-1) * speed A (scale J ε w)) ∧
      ContDiffAt ℝ ∞ (uncurry F) (scale J ε w) ∧ tensorPDE m A F f (scale J ε w)) :
    PolynomialSlope m (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε))) z.1 z.2 := by
  let T := (0 : SlopeSpace n →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  let L := (ContactChart.reorder Z).symm.toContinuousLinearMap.comp T
  refine PolynomialSlope.tensor (le_refl m) (0,1,0) L (ε • f (scale J ε z).1) ?_
  have ht : Tendsto (fun q : SlopeSpace n => (z.1,q)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto z.2
  filter_upwards [ht.eventually h] with q hq
  obtain ⟨he,hl,hd,hp⟩ := hq
  have ei : (0,1,0) + L q = dir (J.symm q) := by
    change ((0,1,0) : Space Z) + ((J.symm q).1,0,(J.symm q).2) = _
    simp [dir]
  rw [ei]
  exact scaled_tensor_pde m J he hl hd hp

end
end OnePatch.Physical.Geometry.Contour.SprayPatchND
