import PMGerm

/-! Locality of the two quadraticity conditions. Agreement on a product
neighborhood controls the base derivative at every nearby slope. -/
namespace OnePatch.Angular.Calculus.Realization
open Filter Function
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v u : (ℝ × E) × E → ℂ} {y : ℝ × E} {q : E}

theorem localized_quadratic (h : v =ᶠ[𝓝 (y,q)] u)
    (hu : QuadraticSlope (curry u) y q) : QuadraticSlope (curry v) y q := by
  obtain ⟨c,l,B,hc⟩ := hu
  have he : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ⟨c,l,B,(h.comp_tendsto he).trans hc⟩

theorem localized_source {χ : ℝ × E → E → ℝ} {g : ℝ × E → E → E}
    {a : ℝ × E → E → ℝ} (h : v =ᶠ[𝓝 (y,q)] u)
    (hu : QuadraticSlope (driftSource χ g a (curry u)) y q) :
    QuadraticSlope (driftSource χ g a (curry v)) y q := by
  obtain ⟨c,l,B,hc⟩ := hu
  have he : Tendsto (fun z : E => (y,z)) (𝓝 q) (𝓝 (y,q)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨c,l,B,?_⟩
  filter_upwards [he.eventually h.eventuallyEq_nhds,hc] with z hz hpoly
  have ha : v =ᶠ[𝓝 (y,z)] u := hz
  have hb : (fun x => curry v x z) =ᶠ[𝓝 y] (fun x => curry u x z) :=
    ha.comp_tendsto (show Tendsto (fun x : ℝ × E => (x,z)) (𝓝 y) (𝓝 (y,z)) from
      tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hd : curry v y =ᶠ[𝓝 z] curry u y :=
    ha.comp_tendsto (show Tendsto (fun x : E => (y,x)) (𝓝 z) (𝓝 (y,z)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [← hpoly,driftSource,driftSource,hb.fderiv_eq,hd.fderiv_eq,hd.eq_of_nhds]

end
end OnePatch.Angular.Calculus.Realization
