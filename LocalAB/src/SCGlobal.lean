import SCJoin
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Reconstruct a globally defined homogeneous primitive using local
smooth extensions that match the integrals only on the original rays. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 160000

variable {E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {O : Set E} {γ : Ray.Family E Q} {F : E × Vel E → ℝ}

def rayPoint (γ : Ray.Family E Q) (q : Q) (t : ℝ) : E × E :=
  ((γ.path q t).1,(γ.path q t).2.val)

def LocalPrimitive (γ : Ray.Family E Q) (F : E × Vel E → ℝ) (O : Set E) : Prop :=
  ∀ x ∈ closure O, ∀ v : Vel E, ∃ f : E × E → ℝ, ∀ᶠ y in 𝓝 (x,v.val),
      ContDiffAt ℝ ∞ f y ∧ ∀ q, ∀ t ∈ Icc 0 (γ.len q), rayPoint γ q t = y →
        f y = ∫ r in (0:ℝ)..t, F (γ.path q r)

def SmoothPrimitive.ofAmbient (f : E × E → ℝ) (hf : ContDiff ℝ ∞ f) :
    SmoothPrimitive (fun z : E × Vel E => f (z.1,z.2.val)) where
  U := fun z => ‖z.2‖ * f (z.1,‖z.2‖⁻¹ • z.2)
  smooth := by
    intro z hz
    have hd : ContDiffAt ℝ ∞ (fun x : E × E => ‖x.2‖) z := contDiffAt_snd.norm ℝ hz
    exact hd.mul (hf.contDiffAt.comp z
      (contDiffAt_fst.prodMk ((hd.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_snd)))
  homogeneous := by
    intro x v r hr
    dsimp only
    rw [norm_smul,v.property,Real.norm_of_nonneg hr.le,mul_one,inv_smul_smul₀ hr.ne']

theorem LocalPrimitive.assemble [FiniteDimensional ℝ E] (h : LocalPrimitive γ F O)
    (hO : IsCompact (closure O))
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O) :
    ∃ u, Ray.Primitive γ F u ∧ Nonempty (SmoothPrimitive u) := by
  let R := fun y : E × E => fun a : ℝ =>
    ∃ q, ∃ t ∈ Icc 0 (γ.len q), rayPoint γ q t = y ∧ a = ∫ r in (0:ℝ)..t, F (γ.path q r)
  have hv : IsCompact {v : E | ‖v‖ = 1} := by
    simpa only [Metric.sphere,dist_zero_right] using isCompact_sphere (0 : E) 1
  have he : ∀ x ∈ closure O ×ˢ {v : E | ‖v‖ = 1}, ∃ f : E × E → ℝ, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ f y ∧ ∀ a, R y a → f y = a := by
    intro z hz
    obtain ⟨f,hf⟩ := h z.1 hz.1 ⟨z.2,hz.2⟩
    refine ⟨f,?_⟩
    filter_upwards [hf] with y hy
    refine ⟨hy.1,?_⟩
    rintro _ ⟨q,t,ht,hqt,rfl⟩
    exact hy.2 q t ht hqt
  obtain ⟨f,hf,hf'⟩ := join_representatives (hO.prod hv) R he
  refine ⟨_,?_,⟨SmoothPrimitive.ofAmbient f hf⟩⟩
  intro q t ht
  exact hf' (rayPoint γ q t) ⟨hpaths _ _ ht,(γ.path q t).2.property⟩ _
    ⟨q,t,ht,rfl,rfl⟩

end
end OnePatch.Physical.Geometry.Contour
