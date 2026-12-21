import RChartNormal
import SmoothGerm

/-! A single smooth symmetric acceleration on the ambient space realizes
the real germ in the corrected contact chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 170000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace NormalTail

def symm (A : Acceleration Z) : Acceleration Z :=
  fun x => (1/2 : ℝ) • (A x + (A x).flip)

theorem symm_smooth {A : Acceleration Z} (h : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (symm A) := by
  let L := (ContinuousLinearMap.flipₗᵢ ℝ (Space Z) (Space Z) (Space Z)).toContinuousLinearEquiv
  exact (h.add (L.toContinuousLinearMap.contDiff.comp h)).const_smul (1/2 : ℝ)

theorem symm_diag (A : Acceleration Z) (x u : Space Z) :
    symm A x u u = A x u u := by
  simp only [symm, ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply]
  module

theorem symm_swap (A : Acceleration Z) (x u v : Space Z) :
    symm A x u v = symm A x v u := by
  simp only [symm, ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,add_comm]

theorem symm_zero {A : Acceleration Z} (ha : ∀ u, (A 0 u u).2 = 0)
    (u v : Space Z) : (symm A 0 u v).2 = 0 := by
  have e := ha (v+u)
  simp only [map_add,ContinuousLinearMap.add_apply,Prod.snd_add,ha,add_zero,zero_add] at e
  simp only [symm,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.flip_apply,Prod.smul_snd,Prod.snd_add,e,smul_zero]

end NormalTail

namespace FrameTransport
variable (T : FrameTransport c w)

/-- The sign of A is the acceleration sign, the opposite of the Christoffel sign. -/
structure Realized (C : ContactChart Z c.ev p s) (A : Acceleration Z) : Prop where
  smooth : ContDiff ℝ ∞ A
  swap : ∀ x u v, A x u v = A x v u
  zero : ∀ u v, (A 0 u v).2 = 0
  motion : ∀ᶠ z in 𝓝 p, ∀ v : E, A (C.χ z.1) (T.matrix C.χ z.1 v) (T.matrix C.χ z.1 v) =
    T.acceleration C.χ z.1 v v

theorem realize [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z]
    (h : ContactChart.Adapted c p s T.g.σ C) (hn : T.NormalAt C.χ p.1)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x)
    (hΓ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.Γ x)
    (hi : (T.g.σ p.1).IsInvertible) :
    ∃ A : Acceleration Z, T.Realized C A := by
  have hm := T.matrix_invertible h
  obtain ⟨Γ,hg,hacc⟩ := T.cone_acceleration h hσ hΓ hm (T.inverse_smooth h hi)
  obtain ⟨A,hA,he⟩ := smooth_germ hg
  have ht : Tendsto (fun z : E × V => C.χ z.1) (𝓝 p) (𝓝 0) := by
    rw [← h.center]
    exact C.smooth.self_of_nhds.continuousAt.tendsto.comp continuousAt_fst
  have hu : ∀ᶠ z in 𝓝 p, ∀ v : E, A (C.χ z.1) (T.matrix C.χ z.1 v) (T.matrix C.χ z.1 v) =
      T.acceleration C.χ z.1 v v := by
    filter_upwards [ht.eventually he,hacc] with z hz hv
    rw [← hz]
    exact hv
  refine ⟨NormalTail.symm A,NormalTail.symm_smooth hA,NormalTail.symm_swap A,
    NormalTail.symm_zero ?_,?_⟩
  · intro u
    obtain ⟨e,he'⟩ := hm
    obtain ⟨v,hv⟩ := e.surjective u
    have ht' := hu.self_of_nhds v
    rw [h.center,← he',ContinuousLinearEquiv.coe_coe,hv] at ht'
    rw [ht']
    exact hn v
  · filter_upwards [hu] with z hz
    intro v
    rw [NormalTail.symm_diag,hz]

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
