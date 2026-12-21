import Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Local testing implies vanishing on all compact tests

A partition adapted to the test is sufficient. If the test is nonzero,
rescaled translates of its own squared modulus provide the local weights.
This argument does not require an independent smooth cutoff construction.
-/

namespace OnePatch.Transport
open Filter Set Topology
open scoped ContDiff
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V K : Set E} {L : (E → ℂ) → ℂ} {f : E → ℂ}

/-- A local smooth weight positive at x, obtained from f itself. -/
private theorem local_weight (hf : ContDiff ℝ ∞ f) (hc : IsCompact K)
    (h0 : ∀ z ∉ K, f z = 0) {y : E} (hy : f y ≠ 0)
    {x : E} (hx : x ∈ V) (ho : IsOpen V) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ (∀ z, 0 ≤ w z) ∧ 0 < w x ∧
      ∃ A ⊆ V, IsClosed A ∧ ∀ z ∉ A, w z = 0 := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (continuous_id.sub (continuous_const (y := y))).continuousOn
  let d := (|C|+1) / (r/2)
  have hl : 0 < d := by unfold d; positivity
  let u (z : E) := y + d • (z-x)
  have hu : ContDiff ℝ ∞ u :=
    contDiff_const.add (contDiff_const.smul (contDiff_id.sub contDiff_const))
  let w (z : E) := Complex.normSq (f (u z))
  have hw : ContDiff ℝ ∞ w := by
    have h₁ : ContDiff ℝ ∞ (fun z => (f (u z)).re) := Complex.reCLM.contDiff.comp (hf.comp hu)
    have h₂ : ContDiff ℝ ∞ (fun z => (f (u z)).im) := Complex.imCLM.contDiff.comp (hf.comp hu)
    exact (h₁.mul h₁).add (h₂.mul h₂)
  refine ⟨w,hw,fun _ => Complex.normSq_nonneg _,?_,Metric.closedBall x (r/2),
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub,Metric.isClosed_closedBall,?_⟩
  · simpa [w,u] using Complex.normSq_pos.mpr hy
  intro z hz
  have hu' : u z ∉ K := by
    intro h
    have hh : ‖u z - y‖ ≤ C := hC _ h
    rw [Metric.mem_closedBall,dist_eq_norm,not_le] at hz
    rw [show u z - y = d • (z-x) by simp [u],norm_smul,Real.norm_of_nonneg hl.le] at hh
    have h' := (mul_lt_mul_of_pos_left hz hl).trans_le hh
    rw [show d * (r/2) = |C| + 1 from div_mul_cancel₀ _ (half_pos hr).ne'] at h'
    linarith [le_abs_self C]
  simp [w,h0 _ hu']

/-- The only linearity needed is subtraction of tests on the given open set. -/
def SubOn (L : (E → ℂ) → ℂ) (U : Set E) :=
  ∀ f g, Test U f → Test U g → L (f-g) = L f - L g

private theorem finite_sum {ι : Type*} (h : SubOn L U)
    (g : ι → E → ℂ) (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (hK : K ⊆ U) (hc : IsCompact K) (hk : ∀ i, ∀ x ∉ K, g i x = 0)
    (hz : ∀ i, L (g i) = 0) (s : Finset ι) :
    L (fun x => ∑ i ∈ s, g i x) = 0 := by
  classical
  have ht (s : Finset ι) : Test U (fun x => ∑ i ∈ s, g i x) :=
    ⟨ContDiff.sum (fun i _ => hs i),K,hK,hc,
      fun x hx => Finset.sum_eq_zero fun i _ => hk i x hx⟩
  induction s using Finset.induction_on with
  | empty =>
    have h0 := h _ _ (ht ∅) (ht ∅)
    simp only [sub_self] at h0
    simp only [Finset.sum_empty]
    exact h0
  | @insert i s hi ih =>
    have he : (fun x => ∑ j ∈ insert i s, g j x) - (fun x => ∑ j ∈ s, g j x) = g i := by
      funext x
      rw [Pi.sub_apply,Finset.sum_insert hi,add_sub_cancel_right]
    have he' := h _ _ (ht (insert i s)) (ht s)
    rwa [he,hz,ih,sub_zero,eq_comm] at he'

/-- Recover the full testing statement from absence of support on V. -/
theorem vanishes_of_off (h : SubOn L U) (hv : V ⊆ U) (hoff : V ⊆ Off L) :
    Vanishes L V := by
  classical
  intro φ hφ
  by_cases hn : ∃ y, φ y ≠ 0
  case neg =>
    have he : φ = 0 := funext fun y => Classical.byContradiction fun hy => hn ⟨y,hy⟩
    have h0 := h _ _ (hφ.mono hv) (hφ.mono hv)
    rw [sub_self,sub_self] at h0
    rwa [he]
  obtain ⟨y,hy⟩ := hn
  obtain ⟨hf,K,hK,hc,h0⟩ := hφ
  have hex (i : K) : ∃ (w : E → ℝ) (A : Set E) (O : Set E),
      ContDiff ℝ ∞ w ∧ (∀ z, 0 ≤ w z) ∧ 0 < w i.val ∧
      A ⊆ O ∧ IsClosed A ∧ (∀ z ∉ A, w z = 0) ∧ Vanishes L O := by
    obtain ⟨O,ho,hi,hz⟩ := hoff (hK i.property)
    obtain ⟨w,hw,hp,hi',A,hA,hc',hw'⟩ := local_weight hf hc h0 hy hi ho
    exact ⟨w,A,O,hw,hp,hi',hA,hc',hw',hz⟩
  choose w A O hw using hex
  let G (i : K) := {z : E | 0 < w i z}
  have ho (i : K) : IsOpen (G i) := isOpen_lt continuous_const (hw i).1.continuous
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover G ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,(hw ⟨x,hx⟩).2.2.1⟩)
  let D (z : E) := ∑ i ∈ s, w i z
  have hD : ContDiff ℝ ∞ D := ContDiff.sum fun i _ => (hw i).1
  have hp (z : E) (hz : z ∈ K) : 0 < D z := by
    obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp (hs hz)
    exact Finset.sum_pos' (fun j _ => (hw j).2.1 z) ⟨i,hi,hiz⟩
  let g (i : K) (z : E) := (w i z / D z) • φ z
  have hg (i : K) : ContDiff ℝ ∞ (g i) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ K
    · exact (((hw i).1.contDiffAt.div hD.contDiffAt (hp _ hx).ne').smul hf.contDiffAt)
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hc.isClosed.isOpen_compl.eventually_mem hx] with z hz
      simp only [g,h0 z hz,smul_zero]
  have hg0 (i : K) (x : E) (hx : x ∉ K) : g i x = 0 := by
    simp only [g,h0 x hx,smul_zero]
  have hL (i : K) : L (g i) = 0 := by
    obtain ⟨_,_,_,hA,hc',hw',hz⟩ := hw i
    apply hz
    refine ⟨hg i,K ∩ A i,inter_subset_right.trans hA,hc.inter_right hc',?_⟩
    intro x hx
    by_cases hk : x ∈ K
    · have he : x ∉ A i := fun h' => hx ⟨hk,h'⟩
      simp only [g,hw' _ he,zero_div,zero_smul]
    · exact hg0 _ _ hk
  have he : (fun x => ∑ i ∈ s, g i x) = φ := by
    funext x
    by_cases hx : x ∈ K
    · simp only [g,← Finset.sum_smul,← Finset.sum_div]
      change (D x / D x) • φ x = φ x
      rw [div_self (hp _ hx).ne',one_smul]
    · rw [Finset.sum_eq_zero (fun i _ => hg0 i x hx),h0 x hx]
  rw [← he]
  exact finite_sum h g hg (hK.trans hv) hc hg0 hL s

/-- Local flow uniqueness on one common patch as an identity for all
compact smooth tests, including those meeting many flow boxes. -/
theorem tests_on_patch {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {X : E × ℝ → E × ℝ} {b : E × ℝ → ℂ} {s : E × ℝ → ℝ}
    {L : (E × ℝ → ℂ) → ℂ} {p : E} {T : ℝ} {O : Set E}
    (h : TransportEquation L (O ×ˢ univ) X b)
    (hz : Vanishes L ((O ×ˢ univ) ∩ {x | s x < 0}))
    (ho : IsOpen O) (hp : p ∈ O)
    (htail : ∀ x ∈ O, ∀ t ∉ Icc (-T) T, (x,t) ∈ Off L)
    (hbox : ∀ t ∈ Icc (-T) T, Nonempty (Box Y (O ×ˢ univ) X b s (p,t))) :
    ∃ V : Set E, IsOpen V ∧ p ∈ V ∧ V ⊆ O ∧ Vanishes L (V ×ˢ univ) := by
  obtain ⟨V,hv,hp',hvo,hoff⟩ := common_patch h hz ho hp htail hbox
  exact ⟨V,hv,hp',hvo,vanishes_of_off h.sub (Set.prod_mono hvo Subset.rfl) hoff⟩

end
end OnePatch.Transport

#print axioms OnePatch.Transport.vanishes_of_off
#print axioms OnePatch.Transport.tests_on_patch

