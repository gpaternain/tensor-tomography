import BRStrict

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

/-- Escape from each interior mark has to occur in both time directions. -/
def Escapes (φ : ℝ × (E × E) → E × E) : Prop :=
  ∀ z : E × E, z.1 ∈ closedBall (0:E) 1 → ‖z.2‖ = 1 →
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ 1 < ‖(φ (a,z)).1‖ ∧ 1 < ‖(φ (b,z)).1‖

/-- Uniform escape times by an open cover of the compact unit bundle. -/
theorem escape_bound [FiniteDimensional ℝ E] (hc : Continuous φ) (he : Escapes φ) :
    ∃ R : ℝ, ∀ z : E × E, z.1 ∈ closedBall (0:E) 1 → ‖z.2‖ = 1 →
      ∃ a b : ℝ, -R ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ R ∧
        1 < ‖(φ (a,z)).1‖ ∧ 1 < ‖(φ (b,z)).1‖ := by
  let K := closedBall (0:E) 1 ×ˢ sphere (0:E) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  let U (r : ℝ) := {z : E × E | ∃ a b : ℝ, -r ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ r ∧
    1 < ‖(φ (a,z)).1‖ ∧ 1 < ‖(φ (b,z)).1‖}
  have hU (r : ℝ) : IsOpen (U r) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro z ⟨a,b,ha,h₁,h₂,hb,h₃,h₄⟩
    have h (t : ℝ) : Continuous (fun y => ‖(φ (t,y)).1‖) :=
      (hc.comp (continuous_const.prodMk continuous_id)).fst.norm
    filter_upwards [(h a).continuousAt.eventually (lt_mem_nhds h₃),
      (h b).continuousAt.eventually (lt_mem_nhds h₄)] with y hy hz
    exact ⟨a,b,ha,h₁,h₂,hb,hy,hz⟩
  have hsub : K ⊆ ⋃ r, U r := by
    intro z hz
    obtain ⟨a,b,h₁,h₂,h₃,h₄⟩ := he z hz.1 (by simpa [mem_sphere] using hz.2)
    exact mem_iUnion.mpr ⟨max (-a) b,a,b,neg_le.mp (le_max_left _ _),h₁,h₂,
      le_max_right _ _,h₃,h₄⟩
  have hm : Monotone U := by
    intro r s hrs z
    rintro ⟨a,b,ha,h₁,h₂,hb,h₃,h₄⟩
    exact ⟨a,b,(neg_le_neg hrs).trans ha,h₁,h₂,hb.trans hrs,h₃,h₄⟩
  obtain ⟨r,hr⟩ := hk.elim_directed_cover U hU hsub hm.directed_le
  exact ⟨r,fun z hx hv => hr ⟨hx,by simpa [mem_sphere] using hv⟩⟩

private theorem first_root {B : ℝ → ℝ} (hc : Continuous B)
    {t : ℝ} (ht : 0 < t) (h₀ : B 0 < 0) (he : 0 < B t) :
    ∃ b : ℝ, 0 < b ∧ b ≤ t ∧ B b = 0 ∧ ∀ s ∈ Ico 0 b, B s < 0 := by
  let K := Icc 0 t ∩ {s : ℝ | B s = 0}
  have hk : IsCompact K := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht.le hc.continuousOn
    (show (0:ℝ) ∈ Icc (B 0) (B t) from ⟨h₀.le,he.le⟩)
  obtain ⟨b,hb,hmin⟩ := hk.exists_isLeast ⟨u,hu,hu'⟩
  have hh : B b = 0 := hb.2
  refine ⟨b,hb.1.1.lt_of_ne (by intro h; exact h₀.ne (h.symm ▸ hh)), hb.1.2,hh,?_⟩
  rintro s ⟨hs,hs'⟩
  by_contra! hn
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc hs hc.continuousOn
    (show (0:ℝ) ∈ Icc (B 0) (B s) from ⟨h₀.le,hn⟩)
  exact (not_le_of_gt hs') ((hmin (show r ∈ K from ⟨⟨hr.1,hr.2.trans
    (hs'.le.trans hb.1.2)⟩,hr'⟩)).trans hr.2)

theorem roots {B : ℝ → ℝ} (hc : Continuous B) {l r : ℝ}
    (hl : l < 0) (hr : 0 < r) (h₀ : B 0 < 0) (h₁ : 0 < B l) (h₂ : 0 < B r) :
    ∃ a b : ℝ, l ≤ a ∧ a < 0 ∧ 0 < b ∧ b ≤ r ∧ B a = 0 ∧ B b = 0 ∧
      ∀ s ∈ Ioo a b, B s < 0 := by
  obtain ⟨b,hb,hb',hb₀,hright⟩ := first_root hc hr h₀ h₂
  obtain ⟨a,ha,ha',ha₀,hleft⟩ := first_root (B := fun s => B (-s))
    (hc.comp continuous_neg) (neg_pos.mpr hl) (by simpa using h₀) (by simpa using h₁)
  refine ⟨-a,b,le_neg.mpr ha',neg_lt_zero.mpr ha,hb,hb',ha₀,hb₀,?_⟩
  rintro s ⟨hs,hs'⟩
  rcases le_total 0 s with h|h
  · exact hright s ⟨h,hs'⟩
  · simpa only [neg_neg] using hleft (-s) ⟨neg_nonneg.mpr h,neg_lt.mpr hs⟩

end
end OnePatch.Physical.Geometry.Contour.RayBall
