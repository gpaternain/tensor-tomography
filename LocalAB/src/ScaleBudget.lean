import BoxCandidate

namespace OnePatch.Physical.Geometry
open Set MeasureTheory Boxes Filter CoreNorm Concrete
noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {c A₀ T : ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {q δ d B J : ℝ}
  (μ : Measure (Coord V)) [μ.IsAddHaarMeasure] (ν : Measure V) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 160000


variable {rank M H τ η σ₀ : ℝ}

theorem choose_phase (hH : 1 ≤ H) (ht : 0 < τ) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧ H*q ≤ τ/2 := by
  have hp := zero_lt_one.trans_le hH
  exact ⟨min (1/100) (τ/2/H),by positivity,min_le_left _ _,
    (le_div_iff₀' hp).mp (min_le_right _ _)⟩

theorem choose_scale (ι : Type*) [Fintype ι] (hM : 1 ≤ M)
    (hc : c ≤ 1/16) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1/100)
    (ht : 0 < τ) (he : 0 < η) (price : frameCap ι M rank*q ≤ τ/2) :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ Accept ι c M rank q δ τ η σ₀ := by
  let b := min (1/8) (min (τ/2) η)
  obtain ⟨x,hx,v⟩ := three_prices (frameCap ι M rank) (centreCost ι 12 M) (slopeCost ι M)
    (show 0 < b by unfold b; positivity)
  refine ⟨min x (1/2),by positivity,?_⟩
  intro h A σ hh hh' ha ha' hs hs'
  obtain ⟨w,y,z⟩ := v σ hs (hs'.trans (min_le_left _ _))
  have ht' : b ≤ τ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have he' : b ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hb : b ≤ 1/8 := min_le_left _ _
  have hw : frameCap ι M rank * (q+σ) ≤ τ := by
    rw [mul_add]
    exact (add_le_add price (w.trans ht')).trans (by rw [add_halves])
  have hhalf : σ ≤ 1/2 := hs'.trans (min_le_right _ _)
  have htot : q+σ ≤ 1 := by linarith only [hq',hhalf]
  exact ⟨⟨hc,hd,hd',hh.le,by linarith only [hh',hc],ha,ha',hq.le,htot,
    y.trans hb,(z.trans hb).trans (by norm_num)⟩,
    ⟨frame_large ι hM rank,add_nonneg hq.le hs,htot,hs,by linarith only [hhalf],hw,w.trans he',
      hh.le,ha⟩⟩

def Eliminated (ι : Type*) [DecidableEq ι] [Fintype ι]
    (c q A₀ δ d B J K₁ T rank M σ₀ : ℝ) : Prop :=
  ∀ C₀ K C C₁ K₂ : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {h A N : ℝ},
    h ≤ c/8 → A = h*L → A ≤ A₀ → 1 ≤ N →
    ¬ Candidate μ ν ι c q δ J C₀ K C C₁ K₁ K₂ T rank M σ₀ h A L (Selection μ c δ d B A h N)

theorem geometric_exclusion (ι : Type*) [DecidableEq ι] [Fintype ι] (rank K₁ : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1/20000000) (ha : 0 < A₀) (hT : 0 ≤ T)
    (hd : 0 ≤ d) (hb : 0 < B) (hj : 0 ≤ J) (hM : 1 ≤ M) (hm : A₀ ≤ M) :
    ∃ D : ℝ, 1 ≤ D ∧ ∃ q : ℝ, 0 < q ∧ q ≤ 1/100 ∧
      let δ := q*c^2/D
      Parameters c q A₀ δ d B J ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧
        Eliminated μ ν ι c q A₀ δ d B J K₁ T rank M σ₀ := by
  have hc1 : c ≤ 1 := by linarith only [hc']
  obtain ⟨D,hD,τ,ht,step⟩ := ordered_exclusion μ ν ι K₁ (cellCost ι (frameCap ι M rank))
    (20400*c) (1/200) hc hc1 ha hT hd hb hj (by positivity) (by linarith only [hc']) le_rfl
  obtain ⟨q,hq,hq',price⟩ := choose_phase (frame_large ι hM rank) ht
  obtain ⟨p,η,he,ex⟩ := step q hq hq'
  have hw : q*c^2/D ≤ 1 :=
    (div_le_self (by positivity) hD).trans (mul_le_one₀ p.qmax (by positivity)
      (pow_le_one₀ hc.le hc1))
  obtain ⟨s,hs,acc⟩ := choose_scale (c := c) ι hM (by linarith only [hc']) p.delta.le hw hq hq' ht he price
  refine ⟨D,hD,q,hq,hq',p,s,hs,?_⟩
  intro C₀ K C C₁ K₂
  filter_upwards [ex C₀ K C C₁ K₂,eventually_gt_atTop (0:ℝ)] with L hb' hl
  intro h A N hh ha' hA hn
  exact impossible μ ν acc hb' hm hh hl ha' hA hn

end
end OnePatch.Physical.Geometry

