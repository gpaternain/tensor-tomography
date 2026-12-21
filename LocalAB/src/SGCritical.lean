import SGBoxFactor
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

namespace OnePatch.Physical.Geometry.Contour.Glancing
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6800

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {B : ℝ × D → ℝ}

/-- A critical point between the two ends prevents an interval from
collapsing to a single transverse root under passage to the limit. -/
def Critical (B : ℝ × D → ℝ) (z : D) (r : ℝ × ℝ × ℝ) : Prop :=
  r.1 ≤ 0 ∧ 0 ≤ r.2.1 ∧ r.1 ≤ r.2.2 ∧ r.2.2 ≤ r.2.1 ∧
  B (r.1,z) = 0 ∧ B (r.2.1,z) = 0 ∧ normal B (r.2.2,z) = 0 ∧
  ∀ t : ℝ, r.1 < t → t < r.2.1 → B (t,z) ≤ 0

theorem critical_closed (hs : ContDiff ℝ ∞ B) :
    IsClosed {p : D × ℝ × ℝ × ℝ | Critical B p.1 p.2} := by
  have ha : Continuous fun p : D × ℝ × ℝ × ℝ => p.2.1 := continuous_snd.fst
  have hb : Continuous fun p : D × ℝ × ℝ × ℝ => p.2.2.1 := continuous_snd.snd.fst
  have hc : Continuous fun p : D × ℝ × ℝ × ℝ => p.2.2.2 := continuous_snd.snd.snd
  have hf : Continuous B := hs.continuous
  have hn : Continuous (normal B) := (normal_smooth hs).continuous
  have ht : IsClosed {p : D × ℝ × ℝ × ℝ |
      ∀ t : ℝ, p.2.1 < t → t < p.2.2.1 → B (t,p.1) ≤ 0} := by
    rw [setOf_forall]
    apply isClosed_iInter
    intro t
    rw [← isOpen_compl_iff]
    simp only [compl_setOf, not_forall, exists_prop, not_le]
    exact ((isOpen_lt ha continuous_const).inter ((isOpen_lt continuous_const hb).inter
      (isOpen_lt continuous_const (hf.comp (continuous_const.prodMk continuous_fst)))))
  unfold Critical
  simp only [setOf_and]
  exact (isClosed_le ha continuous_const).inter ((isClosed_le continuous_const hb).inter
    ((isClosed_le ha hc).inter ((isClosed_le hc hb).inter
      ((isClosed_eq (hf.comp (ha.prodMk continuous_fst)) continuous_const).inter
        ((isClosed_eq (hf.comp (hb.prodMk continuous_fst)) continuous_const).inter
          ((isClosed_eq (hn.comp (hc.prodMk continuous_fst)) continuous_const).inter ht))))))

theorem critical_local {p : D} {R : ℝ} {P : D → ℝ × ℝ × ℝ → Prop}
    (hs : ContDiff ℝ ∞ B)
    (h : ∀ r, Critical B p r → ∀ᶠ y : D × ℝ × ℝ × ℝ in 𝓝 (p,r), P y.1 y.2) :
    ∀ᶠ z in 𝓝 p, ∀ r : ℝ × ℝ × ℝ, -R ≤ r.1 → r.2.1 ≤ R → Critical B z r → P z r := by
  let K := Icc (-R) R
  have hk : IsCompact K := isCompact_Icc
  have hh : ∀ᶠ z in 𝓝 p, ∀ r ∈ K ×ˢ K ×ˢ K, Critical B z r → P z r := by
    refine (hk.prod (hk.prod hk)).eventually_forall_of_forall_eventually ?_
    intro r _
    by_cases hr : Critical B p r
    · exact (h r hr).mono fun _ hy _ => hy
    · filter_upwards [(critical_closed hs).isOpen_compl.eventually_mem
        (show (p,r) ∈ {y | Critical B y.1 y.2}ᶜ from hr)] with y hy hc
      exact (hy hc).elim
  filter_upwards [hh] with z hz r hr hr' hc
  have hac := hc.2.2.1
  have hcb := hc.2.2.2.1
  exact hz r ⟨⟨hr,hac.trans (hcb.trans hr')⟩,⟨hr.trans (hac.trans hcb),hr'⟩,
    hr.trans hac,hcb.trans hr'⟩ hc

end
end OnePatch.Physical.Geometry.Contour.Glancing
