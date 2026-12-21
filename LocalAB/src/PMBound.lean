import PMShift
import RGaussTaylor

/-! The Hessian of a scalar phase has a common Lipschitz constant on
all slope fibers. A compactly supported perturbation of a constant has
jointly compact first, second, and third slope derivatives. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000


section Derivatives
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X → E → V}

theorem slope_derivative_compact (hs : ContDiff ℝ ∞ (uncurry f))
    (hc : HasCompactSupport (uncurry f)) :
    ContDiff ℝ ∞ (uncurry (fun y => fderiv ℝ (f y))) ∧
    HasCompactSupport (uncurry (fun y => fderiv ℝ (f y))) := by
  have h : ContDiff ℝ ∞ (uncurry (fun z : X × E => f z.1)) :=
    hs.comp (contDiff_fst.fst.prodMk contDiff_snd)
  refine ⟨h.fderiv contDiff_snd (by simp),hc.mono' ?_⟩
  intro z hz
  by_contra hzero
  let g (x : E) := (z.1,x)
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk contDiff_id
  have he : fderiv ℝ (uncurry f ∘ g) z.2 = 0 := by
    rw [fderiv_comp _ (hs.differentiable (by simp) _) (hg.differentiable (by simp) _),
      show g z.2 = z from rfl,fderiv_of_not_mem_tsupport ℝ hzero]
    rfl
  exact hz he

theorem uniform_slice_bound (hs : ContDiff ℝ ∞ (uncurry f)) (hc : HasCompactSupport (uncurry f)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y x, ‖f y x‖ ≤ K := by
  obtain ⟨K,hK⟩ := (hc.isCompact_range hs.continuous).exists_bound_of_continuousOn
    continuous_id.continuousOn
  exact ⟨max K 0,le_max_right _ _,fun y x =>
    (hK _ (Set.mem_range_self (y,x))).trans (le_max_left _ _)⟩

end Derivatives

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem CompactPhase.slope_bounds {p : ℝ × E → E → ℝ}
    (hp : CompactPhase p) (hn : ∀ y q, p y q ≤ 0) :
    ∃ c M L G : ℝ, 0 < c ∧ (∀ y, SlopeCutoff (p y) (slopeGradient p y) c M L) ∧
      (∀ y q, ‖slopeGradient p y q‖ ≤ G) := by
  obtain ⟨hs,b,hc⟩ := hp.unpacked
  let D (y : ℝ × E) := fderiv ℝ (p y)
  let H (y : ℝ × E) := fderiv ℝ (D y)
  have hd : ContDiff ℝ ∞ (uncurry D) ∧ HasCompactSupport (uncurry D) := by
    have he : (fun y => fderiv ℝ (fun q => p y q - b)) = D := by
      funext y q
      exact fderiv_sub_const b
    have h := slope_derivative_compact (f := fun y q => p y q - b)
      (hs.sub (contDiff_const (c := b))) hc
    rwa [he] at h
  have hh : ContDiff ℝ ∞ (uncurry H) ∧ HasCompactSupport (uncurry H) :=
    slope_derivative_compact hd.1 hd.2
  have ht := slope_derivative_compact hh.1 hh.2
  obtain ⟨G,_,hg⟩ := uniform_slice_bound hd.1 hd.2
  obtain ⟨M,hM,hm⟩ := uniform_slice_bound hh.1 hh.2
  obtain ⟨L,hL,hl⟩ := uniform_slice_bound ht.1 ht.2
  refine ⟨M+2,M,L,G,by linarith,fun y => ?_,fun y x => ?_⟩
  · have hd' : ContDiff ℝ ∞ (D y) := hd.1.comp (contDiff_const.prodMk contDiff_id)
    have hh' : ContDiff ℝ ∞ (H y) := hh.1.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨hp.hasDeriv y,⟨H y,?_,hm y,?_⟩,hn y,hM,hL,le_rfl⟩
    · intro x
      simp_rw [slopeGradient_eq]
      exact (hd'.differentiable (by simp) x).hasFDerivAt
    · intro x z
      exact (convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
        (fun q _ => hh'.differentiable (by simp) q) (fun q _ => hl y q)
        (Set.mem_univ z) (Set.mem_univ x)
  · rw [slopeGradient_norm]
    exact hg y x

end
end OnePatch.Angular.Calculus.Realization
