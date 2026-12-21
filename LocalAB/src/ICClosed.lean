import IAFlow

namespace OnePatch.Physical.Geometry.Contour.RayBall

open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {ρ : E → ℝ}

/-- No conjugate points up to and including the endpoints of closed
segments of the original ball. -/
def ClosedNoConjugate (φ : ℝ × (E × E) → E × E) : Prop :=
  ∀ z : E × E, z.1 ∈ closedBall (0:E) 1 → ‖z.2‖ = 1 → ∀ t : ℝ, 0 < t →
    (∀ s ∈ Icc 0 t, (φ (s,z)).1 ∈ closedBall (0:E) 1) →
      (fderiv ℝ (expFlow φ z.1) (t • z.2)).IsInvertible

/-- On bounded time intervals the absence of conjugate endpoints persists
on closed balls of nearby radii. The field D is the continuous extension
of the exponential differential across the zero section. -/
theorem closed_noConjugate_uniform [FiniteDimensional ℝ E]
    (hc : Continuous φ) (hn : ClosedNoConjugate φ)
    (D : ℝ × (E × E) → (E →L[ℝ] E))
    (hcont : ∀ p : ℝ × (E × E), ‖p.2.2‖ = 1 → ContinuousAt D p)
    (hzero : ∀ x ∈ closedBall (0:E) 1, ∀ v : E, ‖v‖ = 1 → (D (0,x,v)).IsInvertible)
    (hpos : ∀ {t : ℝ}, 0 < t → ∀ x v : E, ‖v‖ = 1 →
      D (t,x,v) = fderiv ℝ (expFlow φ x) (t • v)) (T : ℝ) :
    ∀ᶠ r in 𝓝 (1:ℝ), ∀ z : E × E, z.1 ∈ closedBall (0:E) r → ‖z.2‖ = 1 →
      ∀ t ∈ Ioc 0 T, (∀ s ∈ Icc 0 t, (φ (s,z)).1 ∈ closedBall (0:E) r) →
        (fderiv ℝ (expFlow φ z.1) (t • z.2)).IsInvertible := by
  let K := Icc 0 T ×ˢ (closedBall (0:E) 2 ×ˢ sphere (0:E) 1)
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
  let P (r : ℝ) (p : ℝ × (E × E)) := 0 ≤ p.1 → p.2.1 ∈ closedBall (0:E) r →
    (∀ s ∈ Icc 0 p.1, (φ (s,p.2)).1 ∈ closedBall (0:E) r) → (D p).IsInvertible
  have loc : ∀ p ∈ K, ∀ᶠ q : ℝ × ℝ × E × E in 𝓝 ((1:ℝ),p), P q.1 q.2 := by
    rintro ⟨t,x,v⟩ ⟨⟨ht,_⟩,_,hv⟩
    change 0 ≤ t at ht
    have hu : ‖v‖ = 1 := by simpa [mem_sphere] using hv
    by_cases hx : x ∈ closedBall (0:E) 1
    · by_cases hpath : ∀ s ∈ Icc 0 t, (φ (s,x,v)).1 ∈ closedBall (0:E) 1
      · have hD : (D (t,x,v)).IsInvertible := by
          rcases ht.eq_or_lt with h | h
          · rw [← h]
            exact hzero x hx v hu
          · rw [hpos h x v hu]
            exact hn (x,v) hx hu t h hpath
        have hop : IsOpen {A : E →L[ℝ] E | A.IsInvertible} := ContinuousLinearEquiv.isOpen
        have hD' : ContinuousAt (fun q : ℝ × ℝ × E × E => D q.2) (1,t,x,v) :=
          (hcont (t,x,v) hu).comp (f := Prod.snd) continuousAt_snd
        filter_upwards [hD'.eventually (hop.mem_nhds hD)] with q hq
        exact fun _ _ _ => hq
      · simp only [not_forall, Classical.not_imp] at hpath
        obtain ⟨s,hs,hout⟩ := hpath
        -- Truncate the escaping time when the segment is shortened.
        have cont : Continuous (fun q : ℝ × ℝ × E × E => ‖(φ (min s q.2.1,q.2.2)).1‖) :=
          (hc.comp ((continuous_const.min continuous_snd.fst).prodMk continuous_snd.snd)).fst.norm
        have hexc : ∀ᶠ q : ℝ × ℝ × E × E in 𝓝 (1,t,x,v),
            q.1 < ‖(φ (min s q.2.1,q.2.2)).1‖ := by
          apply continuous_fst.continuousAt.eventually_lt cont.continuousAt
          simpa [mem_closedBall,min_eq_left hs.2] using hout
        filter_upwards [hexc] with q hq
        intro ht' _ hp
        have hq' := hp (min s q.2.1) ⟨le_min hs.1 ht',min_le_right _ _⟩
        exact (not_le_of_gt hq (by simpa [mem_closedBall] using hq')).elim
    · have hexc : ∀ᶠ q : ℝ × ℝ × E × E in 𝓝 (1,t,x,v), q.1 < ‖q.2.2.1‖ := by
        apply continuous_fst.continuousAt.eventually_lt continuous_snd.snd.fst.norm.continuousAt
        simpa [mem_closedBall] using hx
      filter_upwards [hexc] with q hq
      intro _ hx' _
      exact (not_le_of_gt hq (by simpa [mem_closedBall] using hx')).elim
  filter_upwards [hK.eventually_forall_of_forall_eventually (P := P) loc,
    gt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with r hr hr'
  intro z hz hu t ht hp
  have hk : (t,z) ∈ K := ⟨⟨ht.1.le,ht.2⟩,closedBall_subset_closedBall hr'.le hz,
    by simpa [mem_sphere] using hu⟩
  rw [← hpos ht.1 z.1 z.2 hu]
  exact hr (t,z) hk ht.1.le hz hp

end
end OnePatch.Physical.Geometry.Contour.RayBall
