import Selected
import ScaleChoice

/-! The width denominator and the weight tolerance precede q. The
spray tolerance is fixed only after the width has been chosen.
The residual constants may depend on all those choices. -/

namespace OnePatch.Physical
open Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000

theorem ordered_exclusion (ι : Type*) [DecidableEq ι] [Fintype ι] (K₁ K₃ ε e : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1) (ha : 0 < A₀) (hT : 0 ≤ T)
    (hd : 0 ≤ d) (hb : 0 < B) (hj : 0 ≤ J) (hε : 0 ≤ ε)
    (he : 4*ε < e) (he' : e ≤ 1/200) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ q : ℝ, 0 < q → q ≤ 1/100 →
      let δ := q*c^2/D
      Parameters c q A₀ δ d B J ∧
      ∃ η : ℝ, 0 < η ∧ ∀ C₀ K C C₁ K₂ : ℝ, ∀ᶠ L : ℝ in atTop,
        Excluded μ ν ι c q A₀ δ d B J C₀ K C C₁ K₁ K₂ T K₃ τ η ε L := by
  obtain ⟨D,hD,hp⟩ := choose_width hc hc' ha hd hb hj
  obtain ⟨t,ht,H⟩ := scale_choice K₃ (jetSum ι K₁ c A₀ T) A₀ (Fintype.card ι)
    (Fintype.card (StarIndex ι)) (Fintype.card (Normal.Index ι)) hε he
  refine ⟨D,hD,t,ht,?_⟩
  intro q hq hq' δ
  have p := hp q hq (hq'.trans (by norm_num))
  obtain ⟨g,hg,R,hR,hs⟩ := H t ht.le le_rfl δ p.delta
  refine ⟨p,g,hg,?_⟩
  intro C₀ K C C₁ K₂
  have hδ : δ ≤ q*c^2 := div_le_self (by positivity) hD
  have hq'' : q*c^2 ≤ 1/100 :=
    (mul_le_of_le_one_right hq.le (pow_le_one₀ hc.le hc')).trans hq'
  exact selected_box μ ν p C₀ K C C₁ K₁ K₂ K₃ t g ε e R hT hδ hq''
    (by linarith only [he,hε]) he' ⟨hR,hs g hg.le le_rfl⟩

end
end OnePatch.Physical
