import SGGlue
import SGSeeley

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem has_weights : Nonempty Weights := by
  obtain ⟨a,ha⟩ := seeley_sequence
  exact ⟨a,fun i => -((2:ℝ)^i),fun _ => neg_neg_of_pos (by positivity),
    fun k => (ha k).summable,fun k => (ha k).tsum_eq⟩

theorem symmetrize {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (f : ℝ × D → ℝ) (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ h : ℝ × D → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ s y, h (-s,y) = h (s,y)) ∧ ∀ s y, h (s,y) = (f (s,y) + f (-s,y)) / 2 := by
  let h := fun z : ℝ × D => (1/2:ℝ) * (f z + f (reflect z))
  have hm : ContDiff ℝ ∞ h := contDiff_const.mul (hf.add (hf.comp (reflect (E := D)).contDiff))
  have hr : HasCompactSupport (f ∘ reflect) := by
    refine HasCompactSupport.of_support_subset_isCompact (hk.image (reflect (E := D)).continuous)
      (fun z hz => ⟨reflect z,subset_tsupport f hz,?_⟩)
    change (- -z.1,z.2) = z
    rw [neg_neg]
  have hh : HasCompactSupport h := (hk.add hr).mul_left
  have he (s : ℝ) (y : D) : h (-s,y) = h (s,y) := by
    change _ * (f (-s,y) + f (- -s,y)) = _ * (f (s,y) + f (-s,y))
    rw [neg_neg,add_comm]
  refine ⟨h,hm,hh,he,?_⟩
  intro s y
  change (1/2:ℝ) * (f (s,y) + f (-s,y)) = _
  ring

theorem square_root_extension (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] :
    ∀ f : ℝ × D → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ g : ℝ × D → ℝ, ContDiff ℝ ∞ g ∧ ∀ t y, 0 ≤ t →
      g (t,y) = (f (Real.sqrt t,y) + f (-Real.sqrt t,y)) / 2 := by
  intro f hf hk
  obtain ⟨A⟩ := has_weights
  obtain ⟨h,hm,hh,he,hf'⟩ := symmetrize f hf hk
  refine ⟨A.extend 0 h,A.smooth 0 hm he hh,?_⟩
  intro t y ht
  rw [Weights.extend,if_pos ht]
  exact hf' _ _

end
end OnePatch.Physical.Geometry.Contour.Glancing
