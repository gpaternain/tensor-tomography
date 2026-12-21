import IRResult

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

/-- Vanishing on all maximal unit-speed chords in the orthonormal frame. -/
def TensorZeroData {m : ℕ} (φ : ℝ × (E × E) → E × E) (f : E → E [×m]→L[ℝ] ℝ) : Prop :=
  ∀ z : E × E, z.1 ∈ ball (0:E) 1 → ‖z.2‖ = 1 → ∀ a b, Span φ z a b →
    (∫ t in a..b, diag (f (φ (t,z)).1) (φ (t,z)).2) = 0

/-- The original ray family follows from two-sided escape and the flow.
Each phase path is defined on the whole real line. Its maximal chord is
shifted so that time zero is the entrance time. -/
theorem tensor_family [FiniteDimensional ℝ E] {m : ℕ} {f : E → E [×m]→L[ℝ] ℝ}
    (hs : ContDiff ℝ ∞ φ) (h0 : ∀ z, φ (0,z) = z)
    (hv : ∀ t z, ‖(φ (t,z)).2‖ = ‖z.2‖)
    (ode : ∀ (s : ℝ) (z : E × E), (φ (s,z)).1 ∈ closedBall (0:E) 1 →
      ‖(φ (s,z)).2‖ = 1 → ∀ᶠ r in 𝓝 s,
      HasDerivAt (fun t => φ (t,z)) (geodesicField g (φ (r,z))) r)
    (he : Escapes φ) (hσ : ContDiff ℝ ∞ g.σ)
    (bd : StrictBoundary g ballFunction (ball (0:E) 1)) (hz : TensorZeroData φ f) :
    ∃ (γ : OnePatch.Ray.Family E (Mark E)) (R : ℝ), Geodesic γ g ∧
      Covers γ (ball (0:E) 1) ∧ (∀ q, Continuous (rayPoint γ q)) ∧
      (∀ q, γ.len q ≤ R) ∧ ray γ (OnePatch.Ray.eval f) = 0 ∧ γ.bd = sphere (0:E) 1 ∧
      ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closedBall (0:E) 1 := by
  obtain ⟨R,hR⟩ := travel hs.continuous h0 he bd
  choose a b ha using hR
  let len := fun q => b q - a q
  have span (q : Mark E) : Span φ (point q) (a q) (b q) := (ha q).2.2
  have speed (q : Mark E) (t : ℝ) : ‖(φ (t,point q)).2‖ = 1 :=
    (hv t _).trans q.2.property
  let c : Mark E → ℝ → E × Vel E := fun q t =>
    ((φ (t + a q,point q)).1,⟨(φ (t + a q,point q)).2,speed q _⟩)
  let j := fun z : E × Vel E => (z.1,z.2.val)
  have cj (q : Mark E) (t : ℝ) : j (c q t) = φ (t+a q,point q) := rfl
  have c₀ (q : Mark E) : j (c q 0) = φ (a q,point q) := by rw [cj,zero_add]
  have c₁ (q : Mark E) : j (c q (len q)) = φ (b q,point q) := by
    rw [cj, show len q = b q - a q from rfl, sub_add_cancel]
  have ends (x : E) (hx : x ∈ sphere (0:E) 1) (v : Vel E) :
      ∃ᶠ z in 𝓝 (x,v), ∃ q, z = c q 0 ∨ z = c q (len q) := by
    rw [frequently_nhds_iff]
    intro U hu hU
    have hU' := hU.mem_nhds hu
    rw [embedding.nhds_eq_comap,mem_comap] at hU'
    obtain ⟨W,hw,hw'⟩ := hU'
    have hh := near_end (p := (x,v.val)) hs h0 hv ode hσ bd hx v.property hw R
    obtain ⟨q,hq⟩ := nearby_mark hx v hh
    rcases hq (a q) (b q) (ha q).1 (ha q).2.1 (span q) with h|h
    · refine ⟨c q 0, hw' ?_, q, Or.inl rfl⟩
      change j (c q 0) ∈ W
      rwa [c₀]
    · refine ⟨c q (len q), hw' ?_, q, Or.inr rfl⟩
      change j (c q (len q)) ∈ W
      rwa [c₁]
  let γ : OnePatch.Ray.Family E (Mark E) := {
    path := c
    len := len
    pos := fun q => sub_pos.mpr ((span q).1.trans (span q).2.1)
    bd := sphere (0:E) 1
    start := fun q => by
      change (j (c q 0)).1 ∈ sphere (0:E) 1
      rw [c₀]
      exact (span q).2.2.1
    finish := fun q => by
      change (j (c q (len q))).1 ∈ sphere (0:E) 1
      rw [c₁]
      exact (span q).2.2.2.1
    ends := ends }
  have confined (q : Mark E) (t : ℝ) (ht : t ∈ Icc 0 (len q)) :
      (φ (t + a q,point q)).1 ∈ closedBall (0:E) 1 :=
    (span q).closed _ ⟨le_add_of_nonneg_left ht.1,le_sub_iff_add_le.mp ht.2⟩
  refine ⟨γ,R+R,?_,?_,?_,?_,?_,rfl,confined⟩
  · intro q t ht
    have h := ((ode (t+a q) (point q)
      (confined q t (Ioo_subset_Icc_self ht)) (speed q _)).self_of_nhds).scomp t
      ((hasDerivAt_id' t).add_const (a q))
    rw [one_smul] at h
    exact ⟨h.fst,h.snd⟩
  · intro x hx v
    let q : Mark E := (⟨x,hx⟩,v)
    refine ⟨q,-a q,⟨neg_pos.mpr (span q).1,?_⟩,?_⟩
    · change -a q < b q - a q
      linarith [(span q).2.1]
    · have e : j (c q (-a q)) = (x,v.val) := by rw [cj,neg_add_cancel,h0]; rfl
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      exact Prod.ext h₁ (Subtype.ext h₂)
  · intro q
    exact hs.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)
  · intro q
    change b q - a q ≤ R + R
    linarith [(ha q).1,(ha q).2.1]
  · funext q
    let F := fun t : ℝ => diag (f (φ (t,point q)).1) (φ (t,point q)).2
    change (∫ t in (0:ℝ)..(b q - a q), F (t + a q)) = 0
    rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
    have eq := hz (point q) q.1.property q.2.property (a q) (b q) (span q)
    exact eq

end
end OnePatch.Physical.Geometry.Contour.RayBall
