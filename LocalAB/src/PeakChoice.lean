import NoPeaks
import CoreGrowth

namespace OnePatch.Physical.Geometry
open Recenter Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


variable {a C K C₁ K₁ K₂ rank M σ₀ τ η : ℝ} {s : Signals V}


theorem peak_choice (ι : Type*) [DecidableEq ι] [Fintype ι] (rank K₁ : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (hT : 0 < T) (hd : 0 ≤ d)
    (hM : 1 ≤ M) (hm : 8*T ≤ M) :
    ∃ B : ℝ, 0 < B ∧ ∃ D : ℝ, 1 ≤ D ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧
      let δ := q*c^2/D
      Parameters c q (8*T) δ d B (graphShift ι (upperCost ι M)) ∧
      ∃ σ₀ : ℝ, 0 < σ₀ ∧ NoPeaks μ ν ι c q δ d B K₁ T rank M σ₀ := by
  obtain ⟨B,hb,pack⟩ := recentered_bound V
  let J := graphShift ι (upperCost ι M)
  have hj : 0 ≤ J := graphShift_pos _ _
  have ha : 0 < 8*T := by positivity
  have hc1 : c ≤ 1 := by linarith only [hc']
  obtain ⟨D,hD,τ,ht,step⟩ := ordered_exclusion μ ν ι K₁ (cellCost ι (frameCap ι M rank))
    (20400*c) (1/200) hc hc1 ha hT.le hd hb hj (by positivity) (by linarith only [hc']) le_rfl
  obtain ⟨q,hq,hq',price⟩ := choose_phase (frame_large ι hM rank) ht
  obtain ⟨p,η,he,ex⟩ := step q hq hq'
  have hw : q*c^2/D ≤ 1 :=
    (div_le_self (by positivity) hD).trans (mul_le_one₀ p.qmax (by positivity)
      (pow_le_one₀ hc.le hc1))
  obtain ⟨s,hs,acc⟩ := choose_scale (c := c) ι hM (by linarith only [hc']) p.delta.le hw hq hq' ht he price
  refine ⟨B,hb,D,hD,q,hq,hq',p,s,hs,?_⟩
  apply no_peaks μ ν hc (by linarith only [hc']) hb pack hm acc
  intro C₀ K C C₁ K₂
  filter_upwards [ex C₀ K C C₁ K₂,eventually_gt_atTop (0:ℝ)] with L hb' hl
  intro h A N hh ha' hA hn
  exact impossible μ ν acc hb' hm hh hl ha' hA hn


variable {H : ℝ}

theorem control (p : NoPeaks μ ν ι c q δ d B K₁ T rank M σ₀)
    (hc : c ≤ 1/20000000) (ha : a ≤ 1/100) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (g : CoreGrowth s a c H T) (r : Realizes μ ν ι s a c q δ d B K C₁ K₁ K₂ T rank M σ₀) :
    ∃ (C : ℝ) (b : Family μ s a c δ C T) (R₀ : ℝ),
      1 ≤ C ∧ Bridge.EventuallyExcluded b.boxes R₀ := by
  obtain ⟨C,hC,u⟩ := g.inputs μ ha
  obtain ⟨hint,hexp⟩ := u δ hd hd'
  have b := make_family ha hc hC hint hexp
  obtain ⟨R₀,he⟩ := p b hC r
  exact ⟨C,b,R₀,hC,he⟩

end
end OnePatch.Physical.Geometry

