import SCPrimitive
import SmoothGerm

/-! Smooth representatives of the integrals need not agree outside
the true lifted rays. A finite partition joins their values there. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 160000

theorem join_representatives {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] {K : Set A} (hK : IsCompact K)
    (R : A → ℝ → Prop)
    (hlocal : ∀ x ∈ K, ∃ f : A → ℝ, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧
      ∀ c, R y c → f y = c) :
    ∃ f : A → ℝ, ContDiff ℝ ∞ f ∧ ∀ x ∈ K, ∀ c, R x c → f x = c := by
  classical
  have patch (x : K) : ∃ (U : Set A) (f : A → ℝ), IsOpen U ∧ x.val ∈ U ∧
      ContDiff ℝ ∞ f ∧ ∀ y ∈ U, ∀ c, R y c → f y = c := by
    obtain ⟨g,hg⟩ := hlocal x.val x.property
    obtain ⟨f,hf,he⟩ := smooth_germ (hg.mono fun _ h => h.1)
    obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (hg.and he)
    refine ⟨U,f,ho,hx,hf,fun y hy c h => ?_⟩
    exact (hU hy).2.symm.trans ((hU hy).1.2 _ h)
  choose U f ho hx hf he using patch
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U ho (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  choose w hw dw hpos using fun i => (ho i).exists_smooth_support_eq
  obtain ⟨b,hb,db,hb'⟩ := hK.isClosed.isOpen_compl.exists_smooth_support_eq
  let D := fun y => b y + ∑ i ∈ s, w i y
  have hd (y : A) : D y ≠ 0 := by
    have hw₀ : ∀ i ∈ s, 0 ≤ w i y := fun i _ => (hpos i (mem_range_self y)).1
    by_cases hy : y ∈ K
    · obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hs hy)
      have hne : w i y ≠ 0 := mem_support.mp (by rw [hw]; exact hy)
      exact (add_pos_of_nonneg_of_pos (hb' (mem_range_self y)).1
        (Finset.sum_pos' hw₀ ⟨i,hi,(hw₀ i hi).lt_of_ne hne.symm⟩)).ne'
    · have hne : b y ≠ 0 := mem_support.mp (by rw [hb]; exact hy)
      exact (add_pos_of_pos_of_nonneg ((hb' (mem_range_self y)).1.lt_of_ne hne.symm)
        (Finset.sum_nonneg hw₀)).ne'
  refine ⟨fun y => (∑ i ∈ s, w i y * f i y) / D y,
    (ContDiff.sum (fun i _ => (dw i).mul (hf i))).div
      (db.add (ContDiff.sum fun i _ => dw i)) hd,?_⟩
  intro y hy c hc
  have hzero : b y = 0 := by
    by_contra h
    have hh : y ∈ Function.support b := h
    rw [hb] at hh
    exact hh hy
  dsimp only
  rw [div_eq_iff (hd y),mul_comm]
  dsimp only [D]
  rw [hzero,zero_add,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i y = 0
  · rw [h,zero_mul,zero_mul]
  have hU : y ∈ U i := by rw [← hw]; exact h
  rw [he _ _ hU c hc]

end
end OnePatch.Physical.Geometry.Contour
