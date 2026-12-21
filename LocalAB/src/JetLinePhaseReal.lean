import JetLinePhaseValue

/-! The complete real translated phase and its radial polynomial law. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Topology Concrete Filter Set Metric MeasureTheory Reflected Complex
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h τ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {u : V} {D : Set (Phase V)}


theorem phase_translation (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀)
    (hc : 0 < c) (hc' : c ≤ 1/200) (hb : 0 < δ*A) (hb' : δ*A ≤ c)
    (hq : 0 ≤ q) (hΛ : omega V c c 7 ⊆ Λ)
    (hs : D ⊆ closedOmega V c (δ*A) (33/16)) (ht : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) :
    PhaseTranslation ι D c q W (Boxes.shift τ u,(0:V)) := by
  refine ⟨phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u),
    fun p => q*c^2*(‖p.val.2‖/(δ*A))^2,phaseLine_small r hp hc hc' hb hb' hs ht hu,
    by fun_prop,fun _ => by positivity,?_⟩
  intro y hy p
  rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs] at hy
  exact phaseLine_value r.coords hp hw (r.contains (jet_box_three hc hb (hs p.property)))
    (jet_translated_mem hc hb' hΛ (hs p.property) ht hu hy)

omit [MeasurableSpace V] [DecidableEq ι] [Fintype ι] [NormedSpace ℝ V] in
theorem scalar_radial_poly (r : ℝ) (K E : ℂ) (q G : ℝ) :
    ∃ a b d : ℂ, ∀ t : ℝ,
      ((((r:ℂ) + (t:ℂ))^2 / K + q * (((r:ℂ)+(t:ℂ)-1)^2 + E)).re + G : ℝ) =
        (a + b * (t:ℂ) + d * (t:ℂ)^2 : ℂ) := by
  refine ⟨(r^2*(K⁻¹).re + q*((r-1)^2 + E.re) + G : ℝ),
    (2*r*(K⁻¹).re + 2*q*(r-1) : ℝ), ((K⁻¹).re + q : ℝ),?_⟩
  intro t
  rw [div_eq_mul_inv]
  simp only [sq,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.sub_im,
    Complex.mul_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  push_cast
  ring

theorem phase_radial_poly (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀) {x : Phase V} (hx : x ∈ Λ) :
    ∃ a b d : ℂ, ∀ t : ℝ, x + t • Boxes.radial V ∈ Λ →
      W.val (x + t • Boxes.radial V) = a + b * (t:ℂ) + d * (t:ℂ)^2 := by
  let D := (univ : Set (Phase V))
  let p : D := ⟨x,mem_univ _⟩
  let l := phaseLine D s a S Y Z u₀ z₀ y₀ d₀ 1 (e 0)
  obtain ⟨α,b,d,h⟩ := scalar_radial_poly (l.r p) (den l (0,p)^4)
    (l.E p + ∑ j,Reflected.slope l j (0,p)^2) q (q*c^2*(‖p.val.2‖/(δ*A))^2)
  refine ⟨α,b,d,?_⟩
  intro t ht
  have h₁ := phaseLine_value (p := p) (u := 0) (τ := 1) (y := t) r hp hw hx ht
  have e₁ : Reflected.radial l (t,p) = (l.r p:ℂ) + (t:ℂ) := by
    simp [Reflected.radial,l,phaseLine]
  have e₂ (j : ι) : Reflected.slope l j (t,p) = Reflected.slope l j (0,p) := by
    simp [Reflected.slope,l,phaseLine]
  refine h₁.trans ?_
  change (((Reflected.W l q (t,p)).re + q*c^2*(‖p.val.2‖/(δ*A))^2 : ℝ) : ℂ) = _
  unfold Reflected.W Reflected.penalty den
  simp_rw [e₁,e₂,add_assoc]
  simpa only [add_assoc] using h t

end
end OnePatch.Physical.Geometry.Contour
