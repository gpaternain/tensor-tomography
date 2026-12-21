import SGMean
namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function IVP intervalIntegral
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]


def reflect : (ℝ × E) →L[ℝ] ℝ × E :=
  (-(ContinuousLinearMap.fst ℝ ℝ E)).prod (ContinuousLinearMap.snd ℝ ℝ E)

variable {f : ℝ × E → Y}

omit [CompleteSpace Y] in
theorem reflected (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (s : ℝ) (y : E) (u : ℝ) (v : E) :
    fderiv ℝ f (-s,y) (-u,v) = fderiv ℝ f (s,y) (u,v) := by
  have h := ((hf.differentiable (by simp)) (-s,y)).hasFDerivAt.comp (s,y)
    (reflect (E := E)).hasFDerivAt
  exact DFunLike.congr_fun (h.unique (((hf.differentiable (by simp)) (s,y)).hasFDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall fun z => he z.1 z.2))) (u,v)

omit [CompleteSpace Y] in
theorem normal_odd (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (s : ℝ) (y : E) : normal f (-s,y) = -normal f (s,y) := by
  have h := reflected hf he s y 1 0
  rw [show ((-1:ℝ),(0:E)) = -((1:ℝ),(0:E)) by simp,map_neg] at h
  exact neg_eq_iff_eq_neg.mp h

omit [CompleteSpace Y] in
theorem normal_even (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (s : ℝ) (y : E) : normal (normal f) (-s,y) = normal (normal f) (s,y) := by
  have hd := (normal_smooth hf).differentiable (by simp)
  have h := (hd (-s,y)).hasFDerivAt.comp (s,y) (reflect (E := E)).hasFDerivAt
  have e := DFunLike.congr_fun (h.unique ((hd (s,y)).hasFDerivAt.neg.congr_of_eventuallyEq
    (Eventually.of_forall fun z => normal_odd hf he z.1 z.2))) (1,0)
  change fderiv ℝ (normal f) (-s,y) (-1,0) = -fderiv ℝ (normal f) (s,y) (1,0) at e
  rw [show ((-1:ℝ),(0:E)) = -((1:ℝ),(0:E)) by simp,map_neg] at e
  exact neg_inj.mp e

omit [CompleteSpace Y] in
theorem next_even (hf : ContDiff ℝ ∞ f) (he : ∀ s y, f (-s,y) = f (s,y))
    (s : ℝ) (y : E) : next f (-s,y) = next f (s,y) := by
  have ha : mean (normal (normal f)) (-s,y) = mean (normal (normal f)) (s,y) := by
    apply intervalIntegral.integral_congr
    intro t _
    change normal (normal f) (-s*t,y) = normal (normal f) (s*t,y)
    rw [neg_mul,normal_even hf he]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  have eq := reflected hf he s y 0 v
  rw [neg_zero] at eq
  unfold next
  rw [ha]
  exact congrArg (fun a => u • ((1/2:ℝ) • mean (normal (normal f)) (s,y)) + a) eq

end
end OnePatch.Physical.Geometry.Contour.Glancing
