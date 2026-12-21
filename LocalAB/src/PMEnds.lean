import PMGerm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth separation of the end region. The cutoff is one on the compact
set, supported in a bounded part of the open set, and zero in a time collar. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 7000


open Metric

theorem smooth_cut_between {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K O : Set X}
    (hk : IsCompact K) (ho : IsOpen O) (ho' : K ⊆ O) :
    ∃ b : X → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∀ x, b x ∈ Set.Icc (0:ℝ) 1) ∧ (∀ x ∈ K, b x = 1) ∧ support b ⊆ O := by
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨R,hR⟩ := hk.isBounded.subset_ball (0 : X)
  have hu : IsOpen (O ∩ ball 0 R) := ho.inter isOpen_ball
  obtain ⟨f,hf,df,rf⟩ := hu.exists_smooth_support_eq
  obtain ⟨g,hg,dg,rg⟩ := hk.isClosed.isOpen_compl.exists_smooth_support_eq
  have hp (x : X) : 0 < f x + g x := by
    have hfx := (rf (Set.mem_range_self x)).1
    have hgx := (rg (Set.mem_range_self x)).1
    by_cases hx : x ∈ K
    · have hn : x ∈ support f := hf.symm.subset ⟨ho' hx,hR hx⟩
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hfx (Ne.symm hn)) hgx
    · have hn : x ∈ support g := hg.symm.subset hx
      exact add_pos_of_nonneg_of_pos hfx (lt_of_le_of_ne hgx (Ne.symm hn))
  let b (x : X) := f x / (f x + g x)
  have hb : support b ⊆ O ∩ ball 0 R := by
    intro x hx
    apply hf.subset
    intro hz
    exact hx (show b x = 0 by simp [b,hz])
  refine ⟨b,df.div (df.add dg) (fun x => (hp x).ne'),?_,?_,?_,fun _ hx => (hb hx).1⟩
  · exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (fun _ hx => ball_subset_closedBall (hb hx).2)
  · intro x
    exact ⟨div_nonneg (rf (Set.mem_range_self x)).1 (hp x).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right (rg (Set.mem_range_self x)).1) (hp x).le⟩
  · intro x hx
    have hz : g x = 0 := by
      by_contra hn
      exact (hg.subset hn) hx
    exact (div_eq_one_iff_eq (hp x).ne').mpr (by rw [hz,add_zero])

theorem exists_end_phase {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K O : Set ((ℝ × E) × E)}
    (hk : IsCompact K) (ho : IsOpen O) (ho' : K ⊆ O)
    (ht : ∃ s : ℝ, s < 1/4 ∧ ∀ z ∈ O, |z.1.1| ≤ s) :
    ∃ j : ℝ × E → E → ℝ, CompactPhase j ∧ (∀ y q, j y q ≤ 0) ∧
      (∀ z ∈ K, j z.1 z.2 = 0) ∧ (∀ y q, j y q ≠ -10 → (y,q) ∈ O) := by
  obtain ⟨b,db,hb,rb,hk',hO⟩ := smooth_cut_between hk ho ho'
  let j (y : ℝ × E) (q : E) := 10 * b (y,q) - 10
  have hJ (y : ℝ × E) (q : E) (h : j y q ≠ -10) : (y,q) ∈ O := by
    apply hO
    intro hz
    apply h
    simp only [j,hz,mul_zero,zero_sub]
  refine ⟨j,?_,?_,?_,hJ⟩
  · let L := (Homeomorph.prodAssoc ℝ E E).symm
    have hL : ContDiff ℝ ∞ (⇑L) :=
      (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
    refine ⟨(contDiff_const.mul (db.comp hL)).sub contDiff_const,⟨-10,?_⟩,?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact (hb.comp_homeomorph L)
      intro z hz
      apply subset_tsupport
      intro he
      have he' : b ((z.1,z.2.1),z.2.2) = 0 := he
      exact hz (by simp [j,he'])
    · obtain ⟨s,hs,h⟩ := ht
      refine ⟨s,hs,fun t ht => ⟨-10,fun x q => ?_⟩⟩
      exact Classical.byContradiction fun hn => (not_le_of_gt ht) (h _ (hJ (t,x) q hn))
  · intro y q
    unfold j
    linarith [(rb (y,q)).2]
  · intro z hz
    change 10 * b z - 10 = 0
    rw [hk' z hz,mul_one,sub_self]

end
end OnePatch.Angular.Calculus.Realization
