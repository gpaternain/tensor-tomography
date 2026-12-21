import IRRoot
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


/-- Complete chords may be marked at any interior unit vector. -/
abbrev Mark (E : Type) [NormedAddCommGroup E] := (ball (0:E) 1) × Vel E

def point (q : Mark E) : E × E := (q.1.val,q.2.val)

/-- A maximal open interval about the mark on which the trajectory stays inside. -/
def Span (φ : ℝ × (E × E) → E × E) (z : E × E) (a b : ℝ) : Prop :=
  a < 0 ∧ 0 < b ∧ (φ (a,z)).1 ∈ sphere (0:E) 1 ∧ (φ (b,z)).1 ∈ sphere (0:E) 1 ∧
    ∀ t ∈ Ioo a b, (φ (t,z)).1 ∈ ball (0:E) 1

/-- Vanishing of the geodesic integral on every maximal unit chord. -/
def ZeroData (φ : ℝ × (E × E) → E × E) (f : E → Tensor E) : Prop :=
  ∀ z : E × E, z.1 ∈ ball (0:E) 1 → ‖z.2‖ = 1 → ∀ a b, Span φ z a b →
  (∫ t in a..b, pair (f (φ (t,z)).1) (φ (t,z)).2 (φ (t,z)).2) = 0

omit [InnerProductSpace ℝ E] in
theorem Span.closed {z : E × E} {a b : ℝ} (h : Span φ z a b) :
    ∀ t ∈ Icc a b, (φ (t,z)).1 ∈ closedBall (0:E) 1 := by
  rintro t ⟨ht,hu⟩
  rcases ht.eq_or_lt with he|ht
  · exact he ▸ sphere_subset_closedBall h.2.2.1
  rcases hu.eq_or_lt with he|hu
  · exact he.symm ▸ sphere_subset_closedBall h.2.2.2.1
  exact ball_subset_closedBall (h.2.2.2.2 _ ⟨ht,hu⟩)

theorem Span.critical {z : E × E} {a b : ℝ} (h : Span φ z a b)
    (hs : ContDiff ℝ ∞ φ) (bd : StrictBoundary g ballFunction (ball (0:E) 1)) :
    ∃ c, Critical (fun y => ballFunction (φ y).1) z (a,b,c) := by
  refine critical_of_interval (bd.1.comp hs.fst) h.1.le h.2.1.le (h.1.trans h.2.1)
    ((ball_zero _).mp h.2.2.1) ((ball_zero _).mp h.2.2.2.1) ?_
  intro t ht
  apply (bd.2.2.1 _).mp
  rw [closure_ball _ one_ne_zero]
  exact h.closed t ht

/-- A single bound and an interval of travel for every mark. -/
theorem travel [FiniteDimensional ℝ E]
    (hc : Continuous φ) (h0 : ∀ z, φ (0,z) = z) (he : Escapes φ)
    (bd : StrictBoundary g ballFunction (ball (0:E) 1)) :
    ∃ R : ℝ, ∀ q : Mark E, ∃ a b : ℝ, -R ≤ a ∧ b ≤ R ∧ Span φ (point q) a b := by
  obtain ⟨r,hr⟩ := escape_bound hc he
  refine ⟨r,?_⟩
  intro q
  let z := point q
  obtain ⟨l,u,hl,hl',hu',hu,ha,hb⟩ :=
    hr z (ball_subset_closedBall q.1.property) q.2.property
  let B := fun t => ballFunction (φ (t,z)).1
  have hc' : Continuous B :=
    bd.1.continuous.comp (hc.comp (continuous_id.prodMk continuous_const)).fst
  have hz : B 0 < 0 := by
    dsimp only [B]
    rw [h0]
    exact (bd.2.1 _).mp q.1.property
  have hh (t : ℝ) (h : 1 < ‖(φ (t,z)).1‖) : 0 < B t := by
    dsimp only [B,ballFunction]
    nlinarith
  obtain ⟨a,b,hla,ha',hb',hbu,ha₀,hb₀,hab⟩ := roots hc' hl' hu' hz (hh l ha) (hh u hb)
  exact ⟨a,b,hl.trans hla,hbu.trans hu,ha',hb',(ball_zero _).mpr ha₀,(ball_zero _).mpr hb₀,
    fun t ht => (bd.2.1 _).mpr (hab t ht)⟩

end
end OnePatch.Physical.Geometry.Contour.RayBall
