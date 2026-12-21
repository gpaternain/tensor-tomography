import NJoint
import NSSpray
import SAdapted
import SISolve

/-! The local angular extension theorem for the rank-two transport
equation in an adapted frame, with arbitrary transverse dimension. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

namespace SprayPatchND
open SprayPatch (field speed pde affine turn SmoothA GermA germ_extend frame_path)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Acceleration Z} {F : Space Z → ℝ × Z → ℂ}
    {f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ} {γ : ℝ → Space Z × (ℝ × Z)}

/-- Fix the polynomial spray before the analytic threshold. Then choose
a scale small enough to fit the germ, and obtain a joint extension directly. -/
theorem joint_of_smooth
    (ha : SmoothA A) (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, pde A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | affine F z}) :
    JointChart F := by
  obtain ⟨J⟩ := plane_identification Z
  obtain ⟨ι,R,hχ,h⟩ := scaled_spray_exists J A ha
  obtain ⟨ρ,hρ,regular⟩ := joint_spray R
  obtain ⟨ε,hε,hρ',he⟩ := SprayPatch.choose_scale hρ h
  have ht : Tendsto (scale J ε) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (scale J ε).continuous.tendsto 0
  let O₀ := scale J ε ⁻¹' interior {z | affine F z}
  have ho : IsOpen O₀ := isOpen_interior.preimage (scale J ε).continuous
  obtain ⟨c,hc,hd,hr⟩ := scaled_path J ε (R := R) hε.ne' hγ ode reg
    (he.mono fun _ hz => hz.2.1)
  let n := 1 + Module.finrank ℝ Z
  let P := fun z : (ℝ × SlopeSpace n) × SlopeSpace n =>
    scale J ε (R.field ε z) = ε • field A (scale J ε z) ∧
    R.lower ε z.1 z.2 = ε * speed A (scale J ε z) ∧
    ContDiffAt ℝ ∞ (uncurry F) (scale J ε z) ∧ pde A F f (scale J ε z)
  have hP : ∀ᶠ z in 𝓝 0, P z := by
    filter_upwards [he,ht.eventually hs,ht.eventually hf] with z h1 h2 h3
    exact ⟨h1.2.1,h1.2.2,h2,h3⟩
  let D₀ := {z : (ℝ × SlopeSpace n) × SlopeSpace n | R.χ z.1 z.2 = 1 ∧ ∀ᶠ y in 𝓝 z, P y}
  have hD : D₀ ∈ 𝓝 0 := (he.mono fun _ hz => hz.1).and hP.eventually_nhds
  obtain ⟨D,O,L,s,t,box,sub,ends,slab⟩ := small_label_box R ε (smooth_ivp _) D₀ hD O₀ ho c hc hd hr
  let B := slopeChart J
  let u := uncurry F ∘ scale J ε
  let v := fun z : (ℝ × SlopeSpace n) × (Fin n → ℝ) =>
    u (z.1,slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) z.2)
  refine ⟨n,v,ε⁻¹ • (K J).toContinuousLinearMap,B,?_,?_⟩
  · apply regular ε hε hρ' D O L s t box slab hχ (fun _ hz => (sub hz).1) u
    · intro z hz
      have hp : P z := (sub hz).2.self_of_nhds
      exact (hp.2.2.1.comp z (scale J ε).contDiff.contDiffAt).contDiffWithinAt
    · exact fun _ hz => scaled_source J (A := A) (f := f) (sub hz).2
    · intro z hz
      have hx : scale J ε z ∈ interior {w | affine F w} := ends hz
      have hh := interior_subset hx
      exact scaled_affine J hh
  · intro x y
    change uncurry F (scale J ε (ε⁻¹ • K J x,
      slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) (slopeChart J y))) = _
    rw [slopeChart_eq]
    exact congrArg (uncurry F) (scale_back J ε hε.ne' (x,y))

/-- Smooth extension of the acceleration is needed only to introduce a cutoff.
It leaves the equation and the marked chord unchanged near their centers. -/
theorem joint_of_germ
    (ha : GermA A)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, pde A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | affine F z}) :
    JointChart F := by
  obtain ⟨B,hB,he⟩ := germ_extend A ha
  have ht : Tendsto (fun t => (γ t).1) (𝓝 0) (𝓝 0) := by
    simpa only [hγ, Prod.fst_zero] using ode.self_of_nhds.continuousAt.fst.tendsto
  refine joint_of_smooth (f := f) hB hs ?_ hγ ?_ reg
  · filter_upwards [(continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually he,hf]
      with z hz h
    unfold pde field turn speed at h ⊢
    rwa [← hz]
  · filter_upwards [ht.eventually he,ode] with t he' hd
    unfold field turn at hd ⊢
    rwa [← he']

section
variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

/-- No normality or analytic extension of the chosen chart is required here. -/
theorem joint_at_mark [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    (T : FrameTransport c w) (h : ContactChart.Adapted c p s T.g.σ C)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible)
    (hw : ∀ᶠ z : E × E in 𝓝 (p.1,(c.θ p.2).val),
      ContDiffAt ℝ ∞ (fun z : E × E => ‖z.2‖ * w (z.1,c.radial z.2)) z)
    {γ₀ : ℝ → E × V} {a : ℝ} (hp : γ₀ a = p)
    (vel : ∀ᶠ t in 𝓝 a, HasDerivAt γ₀ (T.X (γ₀ t)) t)
    (his : ∀ᶠ t in 𝓝 a, t ≠ a → Regular c.fields w (γ₀ t)) :
    JointChart (C.difference w 0) := by
  obtain ⟨hs,ha,f,hf⟩ := T.projective_equation h hσ hΓ hi hw
  have ht : Tendsto γ₀ (𝓝 a) (𝓝 p) := by
    rw [← hp]
    exact vel.self_of_nhds.continuousAt
  have reg : ∀ᶠ t in 𝓝 a, t ≠ a → SprayPatch.normalize (T.forward C.χ (γ₀ t)) ∈
      interior {z | affine (C.difference w 0) z} := by
    filter_upwards [ht.eventually (T.projective_regular h hσ hi),his] with t h1 h2 hn
    exact h1 (h2 hn)
  obtain ⟨γ,hγ,ode,ends⟩ := frame_path T h hσ hp vel reg
  exact joint_of_germ (f := f) ha hs hf hγ ode ends

end
end SprayPatchND

end
end OnePatch.Physical.Geometry.Contour
