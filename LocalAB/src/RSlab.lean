import RAdjoint
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

open SchwartzMap
abbrev Phase (E : Type*) := ℝ × E × E
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

section Support
omit [SecondCountableTopology E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure (Phase E))]

/-- Closed support inside the open time slab. The vanishing is local
at both endpoints and is preserved by every directional derivative. -/
def Inside (u : 𝓢(Phase E, ℂ)) : Prop :=
  ∀ z : Phase E, 1/4 ≤ |z.1| → ∀ᶠ y in 𝓝 z, u y = 0

def slab (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ 𝓢(Phase E, ℂ) where
  carrier := {u | Inside u}
  zero_mem' := by intro _ _; exact Eventually.of_forall (fun _ => rfl)
  add_mem' := by
    intro u v hu hv z hz
    filter_upwards [hu z hz,hv z hz] with y hy he
    simp [hy,he]
  smul_mem' := by
    intro c v hv z hz
    filter_upwards [hv z hz] with y hy
    simp [hy]

end Support

variable (E) in
def intoL2 : slab E →ₗ[ℝ] Lp ℂ 2 (volume : Measure (Phase E)) :=
  (toLpCLM ℝ ℂ 2 volume).toLinearMap.comp (slab E).subtype

variable (E) in
theorem intoL2_injective : Injective (intoL2 E) :=
  fun _ _ h => Subtype.ext (injective_toLp (E := Phase E) (F := ℂ) 2 volume h)

variable (E) in
abbrev Test := ↥(LinearMap.range (intoL2 E))

variable (E) in
def identify : slab E ≃ₗ[ℝ] Test E :=
  LinearEquiv.ofInjective (intoL2 E) (intoL2_injective E)

def rep : Test E →ₗ[ℝ] 𝓢(Phase E, ℂ) :=
  (slab E).subtype.comp (identify E).symm.toLinearMap

theorem inside (v : Test E) : Inside (rep v) := ((identify E).symm v).property

theorem rep_identify (v : slab E) : rep (identify E v) = v.val := by
  change ((identify E).symm (identify E v)).val = _
  rw [LinearEquiv.symm_apply_apply]

theorem test_ext {v u : Test E} (h : ∀ z, rep v z = rep u z) : v = u :=
  (identify E).symm.injective (Subtype.ext (SchwartzMap.ext h))

theorem rep_ae (v : Test E) : v.val =ᵐ[volume] rep v := by
  obtain ⟨u,rfl⟩ := (identify E).surjective v
  rw [rep_identify]
  exact u.val.coeFn_toLp 2 volume

theorem inner_rep (v u : Test E) : ⟪v,u⟫ = ∫ z, ⟪rep v z,rep u z⟫ := by
  change ⟪v.val,u.val⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep_ae v,rep_ae u] with z hv hu
  rw [hv,hu]

theorem integrable_rep (v u : Test E) : Integrable (fun z => ⟪rep v z,rep u z⟫) := by
  apply (L2.integrable_inner (𝕜 := ℝ) v.val u.val).congr
  filter_upwards [rep_ae v,rep_ae u] with z hv hu
  simp only [hv,hu]

end
end OnePatch.Angular.Calculus.Realization
