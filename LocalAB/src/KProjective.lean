import KJoint
import KScale
import NProjective

/-! The local angular extension for the projective transport equation at
rank m. A punctured regular trajectory through zero is sufficient. -/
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
open SprayPatch (field speed turn SmoothA GermA germ_extend)

variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Acceleration Z} {F : Space Z → ℝ × Z → ℂ}
    {m : ℕ} {f : Space Z → Space Z [×m]→L[ℝ] ℂ} {γ : ℝ → Space Z × (ℝ × Z)}

/-- Fix the polynomial spray before the analytic threshold. Then choose
a scale small enough to fit the germ, and obtain a joint extension directly. -/
theorem tensor_joint_smooth
    (ha : SmoothA A) (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, tensorPDE m A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | tensorEnd m F z}) :
    JointChart F := by
  obtain ⟨J⟩ := plane_identification Z
  obtain ⟨ι,R,hχ,h⟩ := tensor_spray_exists m J A ha
  obtain ⟨ρ,hρ,regular⟩ := joint_spray_polynomial R
  obtain ⟨ε,hε,hρ',he⟩ := SprayPatch.choose_scale hρ h
  have ht : Tendsto (scale J ε) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (scale J ε).continuous.tendsto 0
  let O₀ := scale J ε ⁻¹' interior {z | tensorEnd m F z}
  have ho : IsOpen O₀ := isOpen_interior.preimage (scale J ε).continuous
  obtain ⟨c,hc,hd,hr⟩ := scaled_path J ε (R := R) hε.ne' hγ ode reg
    (he.mono fun _ hz => hz.2.1)
  let n := 1 + Module.finrank ℝ Z
  let P := fun z : (ℝ × SlopeSpace n) × SlopeSpace n =>
    scale J ε (R.field ε z) = ε • field A (scale J ε z) ∧
    R.lower ε z.1 z.2 = ε * (((m:ℝ)-1) * speed A (scale J ε z)) ∧
    ContDiffAt ℝ ∞ (uncurry F) (scale J ε z) ∧ tensorPDE m A F f (scale J ε z)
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
  · apply regular m ε hε hρ' D O L s t box slab hχ (fun _ hz => (sub hz).1) u
    · intro z hz
      have hp : P z := (sub hz).2.self_of_nhds
      exact (hp.2.2.1.comp z (scale J ε).contDiff.contDiffAt).contDiffWithinAt
    · exact fun _ hz => scaled_tensor_source m J (A := A) (f := f) (sub hz).2
    · intro z hz
      have hx : scale J ε z ∈ interior {w | tensorEnd m F w} := ends hz
      have hh := interior_subset hx
      exact scaled_tensor_end m J hh
  · intro x y
    change uncurry F (scale J ε (ε⁻¹ • K J x,
      slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) (slopeChart J y))) = _
    rw [slopeChart_eq]
    exact congrArg (uncurry F) (scale_back J ε hε.ne' (x,y))

/-- Smooth extension of the acceleration is needed only to introduce a cutoff.
It leaves the equation and the marked chord unchanged near their centers. -/
theorem tensor_joint
    (ha : GermA A)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, tensorPDE m A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | tensorEnd m F z}) :
    JointChart F := by
  obtain ⟨B,hB,he⟩ := germ_extend A ha
  have ht : Tendsto (fun t => (γ t).1) (𝓝 0) (𝓝 0) := by
    simpa only [hγ, Prod.fst_zero] using ode.self_of_nhds.continuousAt.fst.tendsto
  refine tensor_joint_smooth (f := f) hB hs ?_ hγ ?_ reg
  · filter_upwards [(continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually he,hf]
      with z hz h
    unfold tensorPDE field turn speed at h ⊢
    rwa [← hz]
  · filter_upwards [ht.eventually he,ode] with t he' hd
    unfold field turn at hd ⊢
    rwa [← he']

/-- Version with the complex angular extension explicitly exposed. -/
theorem tensor_extension
    (ha : GermA A)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, tensorPDE m A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | tensorEnd m F z}) :
    SingleExtension F :=
  (tensor_joint ha hs hf hγ ode reg).extension

end SprayPatchND
end
end OnePatch.Physical.Geometry.Contour
