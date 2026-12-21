import IRTime
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}


variable {a b : ℝ × ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Segment.eq (ha : Segment φ ρ z a) (hb : Segment φ ρ z b) : a = b := by
  apply Prod.ext
  · apply le_antisymm
    · by_contra! h
      exact (hb.2.2.2.2 a.1 ⟨h,ha.1.trans hb.2.1⟩).ne ha.2.2.1
    · by_contra! h
      exact (ha.2.2.2.2 b.1 ⟨h,hb.1.trans ha.2.1⟩).ne hb.2.2.1
  · apply le_antisymm
    · by_contra! h
      exact (ha.2.2.2.2 b.2 ⟨ha.1.trans hb.2.1,h⟩).ne hb.2.2.2.1
    · by_contra! h
      exact (hb.2.2.2.2 a.2 ⟨hb.1.trans ha.2.1,h⟩).ne ha.2.2.2.1

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Segment.chosen (ha : Segment φ ρ z a) : times φ ρ z = a :=
  Segment.eq (Classical.epsilon_spec (show ∃ p, Segment φ ρ z p from ⟨a,ha⟩)) ha

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Segment.move (ha : Segment φ ρ z a)
    (law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z))
    (t : ℝ) (ht : t ∈ Ioo a.1 a.2) :
    times φ ρ (φ (t,z)) = (a.1-t,a.2-t) := by
  refine Segment.chosen ⟨sub_neg.mpr ht.1,sub_pos.mpr ht.2,?_,?_,?_⟩
  · simp only [law,add_sub_cancel]
    exact ha.2.2.1
  · simp only [law,add_sub_cancel]
    exact ha.2.2.2.1
  · rintro s ⟨hs,hu⟩
    rw [law,add_comm t s]
    exact ha.2.2.2.2 _ ⟨sub_lt_iff_lt_add.mp hs, lt_sub_iff_add_lt.mp hu⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem Segment.fixed (ha : Segment φ ρ z a)
    (law : ∀ (t s : ℝ) (z : E × E), φ (s,φ (t,z)) = φ (t+s,z))
    (t : ℝ) (ht : t ∈ Ioo a.1 a.2) :
    entry φ ρ (φ (t,z)) = entry φ ρ z := by
  simp only [entry,ha.move law t ht,ha.chosen,law,add_sub_cancel]

omit [InnerProductSpace ℝ E] in
/-- Between any two outside times straddling an interior mark there is
exactly one component through the mark. -/
theorem segment_between (hc : Continuous φ) (hρ : Continuous ρ)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r) (h₀ : ρ (φ (0,z)).1 < 0)
    (h₁ : 0 < ρ (φ (l,z)).1) (h₂ : 0 < ρ (φ (r,z)).1) :
    l ≤ (times φ ρ z).1 ∧ (times φ ρ z).2 ≤ r ∧ Segment φ ρ z (times φ ρ z) := by
  have h : Continuous (fun t => ρ (φ (t,z)).1) :=
    hρ.comp (hc.comp (continuous_id.prodMk continuous_const)).fst
  obtain ⟨a,b,ha,h₃,h₄,hb,h₅,h₆,hab⟩ := roots h hl hr h₀ h₁ h₂
  have hh : Segment φ ρ z (a,b) := ⟨h₃,h₄,h₅,h₆,hab⟩
  rw [hh.chosen]
  exact ⟨ha,hb,hh⟩

theorem Segment.critical (ha : Segment φ ρ z a) (hs : ContDiff ℝ ∞ φ)
    (hρ : ContDiff ℝ ∞ ρ) :
    ∃ c, Critical (fun y => ρ (φ y).1) z (a.1,a.2,c) := by
  refine critical_of_interval (hρ.comp hs.fst) ha.1.le ha.2.1.le (ha.1.trans ha.2.1)
    ha.2.2.1 ha.2.2.2.1 ?_
  rintro t ⟨ht,hu⟩
  rcases ht.eq_or_lt with he|ht
  · exact he ▸ ha.2.2.1.le
  rcases hu.eq_or_lt with he|hu
  · exact he.symm ▸ ha.2.2.2.1.le
  exact (ha.2.2.2.2 t ⟨ht,hu⟩).le


end
end OnePatch.Physical.Geometry.Contour.RayBall
