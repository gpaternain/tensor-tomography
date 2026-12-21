import Available
import BufferedBox
import ComplexRadius

namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Laurent.Circle Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a c r : ℝ}

/-- A single spatial neighbourhood suffices for all frequencies and
all admissible centres, including those outside the integration patch. -/
theorem placed_small (ha : a ≤ 1/100) (hc : c ≤ 1/100)
    (hr : 0 < r) (h : 2*a < r^2) (i : Index V a)
    {x : Coord V} (hx : x ∈ Q V (6*c)) :
    spatial (place a i.val x) ∈ ball (0 : Site V) r := by
  let p := place a i.val x
  have hd := i.property
  have hd' : depth a i.val ≤ 4*a/3 := by
    have e := hd.start
    unfold depth at *
    linarith only [e, sq_nonneg i.val.2.1, sq_nonneg ‖i.val.2.2.1‖, sq_nonneg ‖i.val.2.2.2.1‖]
  have hp : 0 < depth a p := (half_pos hd.pos).trans_le (depth_compare ha hc hd hx).1
  have h₁ : -a ≤ p.1 := by
    have hb : -(1/10) ≤ x.1 := by
      linarith only [(mem_Q x _ |>.mp hx).1, hc, neg_le_abs x.1]
    change -a ≤ i.val.1 + depth a i.val * x.1
    linarith only [hd.start,hd',mul_le_mul_of_nonneg_left hb hd.pos.le,hd.pos]
  have hy := sq_nonneg p.2.1
  have hz := sq_nonneg ‖p.2.2.1‖
  have hu := sq_nonneg ‖p.2.2.2.1‖
  unfold depth at hp
  have h₂ : p.1 < a := by linarith only [hp,hy,hz,hu]
  have h₃ : |p.1| ≤ a := abs_le.mpr ⟨h₁,h₂.le⟩
  have hs : |p.1| < r := by
    apply lt_of_pow_lt_pow_left₀ 2 hr.le
    nlinarith only [h₃,ha,h,abs_nonneg p.1]
  change spatial p ∈ ball (0 : Site V) r
  simp only [mem_ball,dist_zero_right,spatial,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
  refine ⟨⟨hs,?_,?_⟩,?_⟩ <;> apply lt_of_pow_lt_pow_left₀ 2 hr.le <;>
    try simp only [sq_abs]
  all_goals linarith only [h,hp,h₁,hy,hz,hu]

theorem region_small (ha : 0 < a) (ha' : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hr : 0 < r) (h : 2*a < r^2) : region V a c ⊆ ball (0 : Site V) r := by
  rintro _ ⟨x,hx,rfl⟩
  have hb : join x 1 ∈ Q V (6*c) := by
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at hx
    rw [mem_Q]
    simp only [join,sub_self,abs_zero]
    exact ⟨by linarith [hx.1.1],by linarith [hx.1.2.1],by linarith [hx.1.2.2],
      by linarith [hx.2],by positivity⟩
  have he := placed_small ha' hc' hr h (originBox V ha (le_refl 4)) hb
  change spatial (place a (0,0,0,0,4) (join x 1)) ∈ _ at he
  rw [placed] at he
  exact he

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → V}
  {μ : Measure (Coord V)} [μ.IsAddHaarMeasure] {ν : Measure V} [ν.IsAddHaarMeasure]
  {U W : Site V → ℝ →ᵇ ℂ} {q T δ d M σ₀ K C₁ K₁ K₂ rank : ℝ}

theorem Cells.localize (ha : a ≤ 1/100) (hc : c ≤ 1/100)
    (hr : 0 < r) (h : 2*a < r^2) (he : EqOn W U (ball 0 r))
    (s : Cells μ ν E U a c q δ d K C₁ K₁ K₂ T rank M σ₀) :
    Cells μ ν E W a c q δ d K C₁ K₁ K₂ T rank M σ₀ := by
  obtain ⟨C,D,R₀,hd,hs⟩ := s
  refine ⟨C,D,R₀,hd,?_⟩
  intro j i hi hj hL
  obtain ⟨hh,Λ,s,k,β,b,S,Y,Z,u₀,z₀,y₀,d₀,σ,Γ,e,hΛ,hy,hZ,hu,hz₀,hy₀,hd₀,hk,rest⟩ :=
    hs j i hi hj hL
  refine ⟨hh,Λ,s,k,β,b,S,Y,Z,u₀,z₀,y₀,d₀,σ,Γ,e,hΛ,hy,hZ,hu,hz₀,hy₀,hd₀,?_,rest⟩
  intro x hx
  rw [he (placed_small ha hc hr h i hx)]
  exact hk x hx

end
end OnePatch.Physical.Geometry.Contour
