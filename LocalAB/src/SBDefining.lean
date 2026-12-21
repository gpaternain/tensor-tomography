import SBTangent

/-! A local defining function gives the precise curves and frame
normalizations needed in the jet argument. -/
namespace OnePatch.Physical.Geometry.Contour.BoundaryJet
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {O : Set E} {g : RankTwo.Frame E}

/-- One defining function for each boundary point. Only its zero set
and the nonvanishing differential are used. -/
def Defining (O : Set E) : Prop :=
  ∀ x ∈ rim O, ∃ r : E → ℝ, ContDiffAt ℝ ∞ r x ∧ fderiv ℝ r x ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, y ∈ rim O ↔ r y = 0

private theorem tangent_curve {x : E} {r : E → ℝ} (hr : ContDiffAt ℝ ∞ r x)
    (hx : r x = 0) (he : ∀ᶠ y in 𝓝 x, y ∈ rim O ↔ r y = 0)
    {b : E} (hb : fderiv ℝ r x b = 1)
    {a : E} (ha : fderiv ℝ r x a = 0) :
    ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c a 0 ∧ ∀ᶠ t in 𝓝 0, c t ∈ rim O := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let l := fderiv ℝ r x
  let F := fun y => y + (r y - l (y-x)) • b
  let I := ContinuousLinearEquiv.refl ℝ E
  have hf : F x = x := by simp [F,hx]
  have hd : HasFDerivAt F (I : E →L[ℝ] E) x := by
    have d₁ := hasFDerivAt_id (𝕜 := ℝ) x
    have d₂ := (hr.differentiableAt (by simp)).hasFDerivAt
    have d := d₁.add ((d₂.sub (l.hasFDerivAt.comp x (d₁.sub_const x))).smul_const b)
    have eq : (I : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E +
        (fderiv ℝ r x - l.comp (ContinuousLinearMap.id ℝ E)).smulRight b := by
      ext y
      simp [I,l]
    rw [eq]
    exact d
  have hs : ContDiffAt ℝ ∞ F x :=
    contDiffAt_id.add ((hr.sub (l.contDiff.contDiffAt.comp x
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have h := hs.hasStrictFDerivAt' hd (by simp)
  let B := h.localInverse F I x
  let p := fun t : ℝ => F x + t • a
  have h0 : p 0 = F x := by simp [p]
  have d : HasDerivAt p a 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add (F x)
  have hp : Tendsto p (𝓝 0) (𝓝 (F x)) := h0 ▸ d.continuousAt.tendsto
  refine ⟨B ∘ p,by rw [comp_apply,h0]; exact h.localInverse_apply_image,?_,?_⟩
  · have dB : HasFDerivAt B (I.symm : E →L[ℝ] E) (p 0) := by
      rw [h0]
      exact h.to_localInverse.hasFDerivAt
    exact dB.comp_hasDerivAt 0 d
  · filter_upwards [hp.eventually h.eventually_right_inverse,
      (h.localInverse_tendsto.comp hp).eventually he] with t ht hy
    apply hy.mpr
    have eq (y : E) : l (F y - x) = r y := by
      rw [show F y - x = (y-x) + (r y - l (y-x)) • b from by unfold F; abel]
      rw [map_add,map_smul,show l b = 1 from hb,smul_eq_mul,mul_one]
      ring
    change r (B (p t)) = 0
    change F (B (p t)) = p t at ht
    rw [← eq,ht]
    simp [p,hf,l,ha]

theorem Defining.hypersurface (h : Defining O) (hn : 1 < Module.rank ℝ E)
    (hi : ∀ x ∈ rim O, (g.σ x).IsInvertible) :
    Hypersurface O g := by
  intro x hx
  obtain ⟨r,hr,hne,he⟩ := h x hx
  let l := fderiv ℝ r x
  obtain ⟨b,hb⟩ : ∃ b, l b = 1 := by
    obtain ⟨v,hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra! hz
      exact hne (ContinuousLinearMap.ext hz)
    exact ⟨(l v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩
  let e := (g.σ x).inverse b
  have hσ : b = g.σ x e := (hi x hx).inverse_apply_eq.mp rfl
  let L := l.comp (g.σ x)
  have hL : L e = 1 := by rw [ContinuousLinearMap.comp_apply,← hσ,hb]
  let K := LinearMap.ker L.toLinearMap
  have hd : Module.finrank ℝ E = 1 + Module.finrank ℝ K := by
    simpa only [Module.finrank_prod,Module.finrank_self] using
      (ContactChart.splitAxis L e hL).toLinearEquiv.finrank_eq
  have hdim : 1 < Module.finrank ℝ E := by
    rw [← Module.finrank_eq_rank] at hn
    exact_mod_cast hn
  have hpos : 0 < Module.finrank ℝ K := by omega
  obtain ⟨w,hw⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hz : w.val ≠ 0 := fun h => hw (Subtype.ext h)
  refine ⟨l,e,OnePatch.Boundary.direction w.val hz,hL,?_,?_⟩
  · change L (‖w.val‖⁻¹ • w.val) = 0
    rw [map_smul,show L w.val = 0 from w.property,smul_zero]
  · exact fun _ ha => tangent_curve hr (he.self_of_nhds.mp hx) he hb ha

end
end OnePatch.Physical.Geometry.Contour.BoundaryJet
