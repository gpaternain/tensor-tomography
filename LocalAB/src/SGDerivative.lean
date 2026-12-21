import SGSum
import SGSupport

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

namespace Weights
variable (A : Weights) {f : ℝ × E → Y}

omit [CompleteSpace Y] in
theorem term_eq (k i : ℕ) (f : ℝ × E → Y) (z : ℝ × E) :
    A.term k i f z =
      A.coeff k i • (next f (squareRoot (A.stretch i z))).comp (A.stretch i) := by
  have he : A.stretch i = A.w i • (D₁ (E := E)) + D₂ := by
    ext <;> simp [stretch,D₁,D₂]

  let L := next f (squareRoot (A.stretch i z))
  change ((A.coeff (k+1) i • L).comp D₁) + (A.coeff k i • L).comp D₂ =
    A.coeff k i • L.comp (A.stretch i)
  rw [he]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,map_add,map_smul,smul_add,smul_smul,coeff,pow_succ,mul_assoc]

theorem sum_term (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) (z : ℝ × E) :
    HasSum (fun i => A.term k i f z) (A.derivativeSum k f z) := by
  have h (j : ℕ) := (A.converges j (next_smooth hf).continuous (next_support hf he hk) z).hasSum
  exact ((leftPart D₁).hasSum (h (k+1))).add ((leftPart D₂).hasSum (h k))

theorem term_bound (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ i z, ‖A.term k i f z‖ ≤ u i := by
  have hu (j : ℕ) := A.uniform j (next_smooth hf).continuous (next_support hf he hk)
  obtain ⟨u,hu₁,hu'⟩ := hu (k+1)
  obtain ⟨v,hv₁,hv'⟩ := hu k
  let P := leftPart (Y := Y) (D₁ (E := E))
  let Q := leftPart (Y := Y) (D₂ (E := E))
  refine ⟨fun i => ‖P‖ * u i + ‖Q‖ * v i,(hu₁.mul_left _).add (hv₁.mul_left _),?_⟩
  intro i z
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu' i z) (norm_nonneg _))
  · exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv' i z) (norm_nonneg _))

theorem series_derivative (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) (z : ℝ × E) (hz : z.1 < 0) :
    HasFDerivAt (A.series k f) (A.derivativeSum k f z) z := by
  let S : Set (ℝ × E) := Iio 0 ×ˢ univ
  let F := fun i (x : ℝ × E) => A.coeff k i • f (squareRoot (A.stretch i x))
  have ho : IsOpen S := isOpen_Iio.prod isOpen_univ
  have hc : Convex ℝ S := (convex_Iio _).prod convex_univ
  have hd : ∀ i x, x ∈ S → HasFDerivAt (F i) (A.term k i f x) x := by
    intro i x hx
    have h : 0 < (A.stretch i x).1 := mul_pos_of_neg_of_neg (A.neg i) hx.1
    rw [term_eq]
    let B : (ℝ × E) →L[ℝ] ℝ × E := A.stretch i
    have dB : HasFDerivAt B B x := B.hasFDerivAt
    have d := (derivative_pos hf he (B x) h).comp x dB
    exact d.const_smul (A.coeff k i)
  obtain ⟨u,hu,bd⟩ := A.term_bound k hf he hk
  rw [← (A.sum_term k hf he hk z).tsum_eq]
  have hz' : z ∈ S := ⟨hz,mem_univ _⟩
  exact hasFDerivAt_tsum_of_isPreconnected hu ho hc.isPreconnected hd
    (fun i x _ => bd i x) hz' (A.converges k hf.continuous hk z) hz'

theorem negative (k : ℕ) (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (hk : HasCompactSupport f) (z : ℝ × E) :
    HasFDerivWithinAt (A.series k f) (A.derivativeSum k f z) (Iic (0:ℝ) ×ˢ univ) z := by
  let S : Set (ℝ × E) := Iio 0 ×ˢ univ
  have ho : IsOpen S := isOpen_Iio.prod isOpen_univ
  have hc : Convex ℝ S := (convex_Iio _).prod convex_univ
  have hD : Continuous (A.derivativeSum k f) :=
    ((leftPart D₁).continuous.comp (A.cont (k+1) (next_smooth hf).continuous
      (next_support hf he hk))).add
    ((leftPart D₂).continuous.comp (A.cont k (next_smooth hf).continuous
      (next_support hf he hk)))
  have hS : closure S = Iic (0:ℝ) ×ˢ (univ : Set E) := by simp [S,closure_prod_eq]
  rw [← hS]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx => (A.series_derivative k hf he hk x hx.1).differentiableAt.differentiableWithinAt)
    hc ho (fun _ _ => (A.cont k hf.continuous hk).continuousWithinAt) ?_
  apply (hD.continuousWithinAt (x := z) (s := S)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (A.series_derivative k hf he hk x hx.1).fderiv.symm

end Weights

end
end OnePatch.Physical.Geometry.Contour.Glancing
