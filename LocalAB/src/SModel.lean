import SmoothGerm
import SChoice
import SRescale
import STSource
import STReorder
import SLBox

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

namespace SprayPatch

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def SmoothA (A : Acceleration Y) := ContDiff ℝ ∞ A

def GermA (A : Acceleration Y) := ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ A y

theorem germ_extend [FiniteDimensional ℝ Y] (A : Acceleration Y) (h : GermA A) :
    ∃ B : Acceleration Y, SmoothA B ∧ A =ᶠ[𝓝 0] B := smooth_germ h
end


variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : Acceleration Z} {F : Space Z → ℝ × Z → ℂ}
    {f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ} {γ : ℝ → Space Z × (ℝ × Z)}

/-- The same cutoff and polynomial spray work for all sufficiently small scales.
Only the comparison maps, the label tube and the pulled-back solution vary. -/
theorem build_model (dim : Module.finrank ℝ Z = 1) (ivp : SmoothIVP (Plane × Plane))
    (ha : SmoothA A) (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, pde A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | affine F z}) :
    SprayModel F := by
  obtain ⟨J⟩ := plane_identification dim
  obtain ⟨ι,R,hχ,h⟩ := scaled_spray_exists J A ha
  refine ⟨ι,R,?_⟩
  intro ρ hρ
  obtain ⟨ε,hε,hρ',he⟩ := choose_scale hρ h
  have ht : Tendsto (scale J ε) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (scale J ε).continuous.tendsto 0
  let O₀ := scale J ε ⁻¹' interior {z | affine F z}
  have ho : IsOpen O₀ := isOpen_interior.preimage (scale J ε).continuous
  obtain ⟨c,hc,hd,hr⟩ := scaled_path J ε (R := R) hε.ne' hγ ode reg
    (he.mono fun _ hz => hz.2.1)
  let P := fun z : (ℝ × Plane) × Plane =>
    scale J ε (R.field ε z) = ε • field A (scale J ε z) ∧
    R.lower ε z.1 z.2 = ε * speed A (scale J ε z) ∧
    ContDiffAt ℝ ∞ (uncurry F) (scale J ε z) ∧ pde A F f (scale J ε z)
  have hP : ∀ᶠ z in 𝓝 0, P z := by
    filter_upwards [he,ht.eventually hs,ht.eventually hf] with z h1 h2 h3
    exact ⟨h1.2.1,h1.2.2,h2,h3⟩
  let D₀ := {z : (ℝ × Plane) × Plane | R.χ z.1 z.2 = 1 ∧ ∀ᶠ y in 𝓝 z, P y}
  have hD : D₀ ∈ 𝓝 0 := (he.mono fun _ hz => hz.1).and hP.eventually_nhds
  obtain ⟨D,O,L,s,t,box,sub,ends,slab⟩ := small_label_box R ε ivp D₀ hD O₀ ho c hc hd hr
  let B := slopeChart J
  refine ⟨ε,D,O,L,s,t,uncurry F ∘ scale J ε, ε⁻¹ • (K J).toContinuousLinearMap,
    B.toContinuousLinearMap,B.symm.toContinuousLinearMap,1,1,hε,hρ',box,slab,hχ,
    fun _ hz => (sub hz).1,?_,?_,?_,fun y => B.symm_apply_apply y,one_pos,one_pos,?_⟩
  · intro z hz
    have hp : P z := (sub hz).2.self_of_nhds
    exact (hp.2.2.1.comp z (scale J ε).contDiff.contDiffAt).contDiffWithinAt
  · exact fun _ hz => scaled_source J (A := A) (f := f) (sub hz).2
  · intro z hz
    have hx : scale J ε z ∈ interior {w | affine F w} := ends hz
    have hh := interior_subset hx
    exact scaled_affine J hh
  · intro x _ y _
    change uncurry F (scale J ε (ε⁻¹ • K J x,
      slopeFrame (EuclideanSpace.basisFun (Fin 2) ℝ) (slopeChart J y))) = _
    rw [slopeChart_eq]
    exact congrArg (uncurry F) (scale_back J ε hε.ne' (x,y))

/-- Smooth extension of the acceleration is needed only to introduce a cutoff.
It leaves the equation and the marked chord unchanged near their centers. -/
theorem model_germ (dim : Module.finrank ℝ Z = 1) (ivp : SmoothIVP (Plane × Plane))
    (ha : GermA A)
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (hf : ∀ᶠ z in 𝓝 0, pde A F f z)
    (hγ : γ 0 = 0) (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ interior {z | affine F z}) :
    SprayModel F := by
  obtain ⟨B,hB,he⟩ := germ_extend A ha
  have ht : Tendsto (fun t => (γ t).1) (𝓝 0) (𝓝 0) := by
    simpa only [hγ, Prod.fst_zero] using ode.self_of_nhds.continuousAt.fst.tendsto
  refine build_model (f := f) dim ivp hB hs ?_ hγ ?_ reg
  · filter_upwards [(continuousAt_fst (p := (0 : Space Z × (ℝ × Z)))).tendsto.eventually he,hf]
      with z hz h
    unfold pde field turn speed at h ⊢
    rwa [← hz]
  · filter_upwards [ht.eventually he,ode] with t he' hd
    unfold field turn at hd ⊢
    rwa [← he']

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
