import PMFlowBox
import PMTimeCut
import PMShrink

/-! A smooth transverse label on a neighbourhood of a compact tube.
Only the zero fibre is constrained at the two ends. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets Metric OnePatch.Midpoint
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*}
    {R : LocalSpray E ι} {ε : ℝ} {u : (ℝ × E) × E → ℂ}
    {D O : Set ((ℝ × E) × E)} {L : (ℝ × E) × E → E × E}
    {s t : ℝ}

structure LabelBox (R : LocalSpray E ι) (ε : ℝ) (D O : Set ((ℝ × E) × E))
    (L : (ℝ × E) × E → E × E) (s t : ℝ) : Prop where
  domain : IsOpen D
  compact : IsCompact (closure D)
  ends : IsOpen O
  sub : O ⊆ D
  center : (0 : (ℝ × E) × E) ∈ D
  label : L 0 = 0
  positive : 0 < s
  order : s < t
  smooth : ∀ z ∈ closure D, ContDiffAt ℝ ∞ L z
  invariant : ∀ z ∈ D, fderiv ℝ L z (R.field ε z) = 0
  inside : ∀ z ∈ closure D, |z.1.1| ≤ t → L z = 0 → z ∈ D
  regular : ∀ z ∈ closure D, |z.1.1| ≤ t → L z = 0 → s ≤ |z.1.1| → z ∈ O

theorem LabelBox.cutoff (h : LabelBox R ε D O L s t) :
    ∃ a : (ℝ × E) × E → ℝ, ContDiff ℝ ∞ a ∧ HasCompactSupport a ∧
      tsupport a ⊆ D ∧ (∀ z, a z ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ z in 𝓝 0, a z = 1) ∧ tsupport (R.derivative ε a) ⊆ O := by
  let T := fun z : (ℝ × E) × E => |z.1.1|
  have hT : Continuous T := continuous_fst.fst.abs
  let W := D ∩ (O ∪ {z | T z < s})
  have hw : IsOpen W := h.domain.inter (h.ends.union (isOpen_lt hT continuous_const))
  let K := closure D ∩ ({z | T z ≤ t} ∩ Wᶜ)
  have hk : IsCompact K :=
    h.compact.inter_right ((isClosed_le hT continuous_const).inter hw.isClosed_compl)
  have hn : ∀ z ∈ K, L z ≠ 0 := by
    rintro z ⟨hz,ht,ho⟩ hl
    apply ho
    refine ⟨h.inside z hz ht hl,?_⟩
    rcases lt_or_ge (T z) s with he|he
    · exact Or.inr he
    · exact Or.inl (h.regular z hz ht hl he)
  obtain ⟨β,hβ,bval,bone,bzero⟩ := transverse_bump (L := L) hk
    (fun z hz => (h.smooth z hz.1).continuousAt.continuousWithinAt) hn
  obtain ⟨θ,hθ,tval,tone,tzero⟩ := exists_time_cut h.positive h.order
  let a := D.indicator (fun z => θ z.1.1 * β (L z))
  have local_zero : ∀ z ∉ W, a =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    by_cases hd : z ∈ closure D
    · by_cases ht : T z ≤ t
      · have h0 := (h.smooth z hd).continuousAt.eventually (bzero z ⟨hd,ht,hz⟩)
        filter_upwards [h0] with w hw'
        by_cases he : w ∈ D <;> simp [a,he,hw']
      · filter_upwards [(isOpen_lt continuous_const hT).mem_nhds (show t < T z from lt_of_not_ge ht)] with w hw'
        have ht' : θ w.1.1 = 0 := tzero _ (le_of_lt hw')
        by_cases he : w ∈ D <;> simp [a,he,ht']
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hd] with w hw'
      exact Set.indicator_of_not_mem (fun hm => hw' (subset_closure hm)) _
  have hsupp : tsupport a ⊆ W := by
    intro z hz
    by_contra hn'
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (local_zero z hn')) hz
  have hd : tsupport a ⊆ D := fun _ hz => (hsupp hz).1
  refine ⟨a,contDiff_iff_contDiffAt.mpr ?_,IsCompact.of_isClosed_subset h.compact
    (isClosed_tsupport a) (hd.trans subset_closure),hd,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ D
    · have e : a =ᶠ[𝓝 z] fun w => θ w.1.1 * β (L w) := by
        filter_upwards [h.domain.mem_nhds hz] with w hw'
        exact Set.indicator_of_mem hw' _
      exact (((hθ.comp contDiff_fst.fst).contDiffAt).mul
        (hβ.contDiffAt.comp z (h.smooth z (subset_closure hz)))).congr_of_eventuallyEq e
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (local_zero z (fun he => hz he.1))
  · intro z
    by_cases he : z ∈ D
    · rw [show a z = _ from Set.indicator_of_mem he (fun w => θ w.1.1 * β (L w))]
      exact ⟨mul_nonneg (tval _).1 (bval _).1,
        mul_le_one₀ (tval _).2 (bval _).1 (bval _).2⟩
    simp [a,he]
  · have hz : T 0 < s := by simpa [T] using h.positive
    have hb : ∀ᶠ x in 𝓝 (L 0), β x = 1 := by rw [h.label]; exact bone
    filter_upwards [h.domain.mem_nhds h.center,
      (isOpen_lt hT continuous_const).mem_nhds hz,
      (h.smooth _ (subset_closure h.center)).continuousAt.eventually hb] with z ha he hf
    simp [a,ha,tone z.1.1 he,hf]
  · intro z hz
    by_contra ho
    suffices hzero : z ∉ tsupport (R.derivative ε a) from hzero hz
    apply not_mem_tsupport_iff_eventuallyEq.mpr
    by_cases hw' : z ∈ W
    · have he : T z < s := hw'.2.resolve_left ho
      have he' : a =ᶠ[𝓝 z] β ∘ L := by
        filter_upwards [h.domain.mem_nhds hw'.1,(isOpen_lt hT continuous_const).mem_nhds he]
          with w hd' ht'
        simp [a,hd',tone w.1.1 ht']
      filter_upwards [h.domain.mem_nhds hw'.1,eventually_eventually_nhds.mpr he'] with w hwd hew
      rw [derivative_local hew]
      exact transported_zero ((h.smooth w (subset_closure hwd)).differentiableAt (by simp))
        (h.invariant w hwd) hβ
    filter_upwards [eventually_eventually_nhds.mpr (local_zero z hw')] with w hew
    rw [derivative_local hew,LocalSpray.derivative,fderiv_const_apply]
    rfl

end
end OnePatch.Angular.Calculus.Realization
