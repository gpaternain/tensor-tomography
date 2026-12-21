import IRSpan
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


private theorem end_zero {B : ℝ × (E × E) → ℝ} {p : E × E} {r : ℝ × ℝ × ℝ}
    (hs : ContDiff ℝ ∞ B) (h : StrictZeros B p)
    (h0 : B (0,p) = 0) (hr : Critical B p r) : r.1 = 0 ∨ r.2.1 = 0 := by
  by_cases ha : r.1 = 0
  · exact Or.inl ha
  by_cases hb : r.2.1 = 0
  · exact Or.inr hb
  have hm : IsLocalMax (fun s => B (s,p)) 0 := by
    filter_upwards [Ioo_mem_nhds (hr.1.lt_of_ne ha) (hr.2.1.lt_of_ne (Ne.symm hb))]
      with s hs'
    exact (hr.2.2.2.2.2.2.2 s hs'.1 hs'.2).trans_eq h0.symm
  have hd : normal B (0,p) = 0 := ((deriv_normal hs 0 p).deriv.symm.trans hm.deriv_eq_zero)
  have hz : Critical B p (0,0,0) := ⟨le_rfl,le_rfl,le_rfl,le_rfl,h0,h0,hd,
    fun _ h₁ h₂ => (lt_asymm h₁ h₂).elim⟩
  exact Or.inl (hr.pair hs h hz).1

/-- Near a marked boundary state one endpoint of every nearby chord
is arbitrarily close. This includes the case of glancing contact. -/
theorem near_end (hs : ContDiff ℝ ∞ φ) (h0 : ∀ z, φ (0,z) = z)
    (hv : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖)
    (ode : ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closedBall (0:E) 1 →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ r in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (r,z))) r)
    (hσ : ContDiff ℝ ∞ g.σ) (bd : StrictBoundary g ballFunction (ball (0:E) 1))
    {p : E × E} (hx : p.1 ∈ sphere (0:E) 1) (hu : ‖p.2‖ = 1)
    {W : Set (E × E)} (hw : W ∈ 𝓝 p) (R : ℝ) :
    ∀ᶠ z in 𝓝 p, ∀ a b, -R ≤ a → b ≤ R → Span φ z a b → φ (a,z) ∈ W ∨ φ (b,z) ∈ W := by
  let B : ℝ × (E × E) → ℝ := fun z => ballFunction (φ z).1
  have hs' : ContDiff ℝ ∞ B := bd.1.comp hs.fst
  have hz : B (0,p) = 0 := by dsimp [B]; rw [h0]; exact (ball_zero _).mp hx
  have strict : StrictZeros B p := strict_zeros bd hσ hs
    (fun s => (hv s p).trans hu) (fun s hx' => ode s p
      (by rw [closure_ball _ one_ne_zero] at hx'; exact hx') ((hv s p).trans hu))
  let P := fun (z : E × E) (r : ℝ × ℝ × ℝ) => φ (r.1,z) ∈ W ∨ φ (r.2.1,z) ∈ W
  have hl : ∀ r, Critical B p r → ∀ᶠ y : (E × E) × ℝ × ℝ × ℝ in 𝓝 (p,r), P y.1 y.2 := by
    intro r hr
    rcases end_zero hs' strict hz hr with ha|hb
    · have hh : Tendsto (fun y : (E × E) × ℝ × ℝ × ℝ => φ (y.2.1,y.1)) (𝓝 (p,r)) (𝓝 p) := by
        have ht := (hs.continuous.comp (continuous_snd.fst.prodMk continuous_fst)).tendsto (p,r)
        simpa only [comp_apply,ha,h0] using ht
      exact (hh.eventually hw).mono fun _ h => Or.inl h
    · have hh : Tendsto (fun y : (E × E) × ℝ × ℝ × ℝ => φ (y.2.2.1,y.1)) (𝓝 (p,r)) (𝓝 p) := by
        have ht := (hs.continuous.comp (continuous_snd.snd.fst.prodMk continuous_fst)).tendsto (p,r)
        simpa only [comp_apply,hb,h0] using ht
      exact (hh.eventually hw).mono fun _ h => Or.inr h
  filter_upwards [critical_local (P := P) (R := R) hs' hl] with z hz' a b ha hb hspan
  obtain ⟨c,hc⟩ := hspan.critical hs bd
  exact hz' (a,b,c) ha hb hc

omit [InnerProductSpace ℝ E] in
theorem embedding : IsInducing (fun z : E × Vel E => (z.1,z.2.val)) :=
  IsInducing.id.prodMap IsInducing.subtypeVal

theorem nearby_mark {x : E} (hx : x ∈ sphere (0:E) 1) (v : Vel E)
    {P : E × E → Prop} (h : ∀ᶠ z in 𝓝 (x,v.val), P z) :
    ∃ q : Mark E, P (point q) := by
  have hc : x ∈ closure (ball (0:E) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hx
  have hh : Tendsto (fun y : E => (y,v.val)) (𝓝 x) (𝓝 (x,v.val)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually (hh.eventually h)).exists
  exact ⟨(⟨y,hy⟩,v),hy'⟩

end
end OnePatch.Physical.Geometry.Contour.RayBall
