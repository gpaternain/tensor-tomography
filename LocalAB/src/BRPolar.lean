import SNCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : VelocityChart E V} {L : E × V → H} {p q : E × V} {τ : ℝ}


/-- A frame velocity has norm one. The derivative of radial scaling
and angular variation is injective away from zero travel time. -/
theorem polar_injective (θ : V → E) (a : V) (h : ∀ b, ‖θ b‖ = 1)
    (hd : DifferentiableAt ℝ θ a) (hi : Injective (fderiv ℝ θ a)) (ht : τ ≠ 0) :
    Injective (fderiv ℝ (fun z : ℝ × V => z.1 • θ z.2) (τ,a)) := by
  have hn : DifferentiableAt ℝ (fun v : E => ‖v‖) (θ a) :=
    (contDiffAt_norm (n := (1 : WithTop ℕ∞)) ℝ (norm_ne_zero_iff.mp ((h a).trans_ne one_ne_zero))).differentiableAt le_rfl
  let N := fderiv ℝ (fun v : E => ‖v‖) (θ a)
  have normal (v : V) : N (fderiv ℝ θ a v) = 0 := by
    have he : (fun v : E => ‖v‖) ∘ θ =ᶠ[𝓝 a] fun _ => (1:ℝ) :=
      Eventually.of_forall h
    have dh := (hn.hasFDerivAt.comp a hd.hasFDerivAt).unique
      ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
    exact DFunLike.congr_fun dh v
  have radial : N (θ a) = 1 := by
    have dr : HasDerivAt (fun r : ℝ => r • θ a) (θ a) 1 := by
      simpa using (hasDerivAt_id' (1:ℝ)).smul_const (θ a)
    have he : ∀ᶠ r in 𝓝 (1:ℝ), ‖r • θ a‖ = r := by
      filter_upwards [lt_mem_nhds zero_lt_one] with r hr
      rw [norm_smul,h,mul_one,Real.norm_eq_abs,abs_of_pos hr]
    exact (hn.hasFDerivAt.comp_hasDerivAt_of_eq 1 dr (one_smul ℝ _).symm).unique
      ((hasDerivAt_id' _).congr_of_eventuallyEq he)
  let A := fderiv ℝ θ a
  have dh := (hasFDerivAt_fst (𝕜 := ℝ) (p := (τ,a))).smul
    (hd.hasFDerivAt.comp (τ,a) hasFDerivAt_snd)
  change Injective (fderiv ℝ (fun z : ℝ × V => z.1 • (θ ∘ Prod.snd) z) (τ,a))
  rw [dh.fderiv]
  intro x y he
  change τ • A x.2 + x.1 • θ a = τ • A y.2 + y.1 • θ a at he
  have hh := congrArg N he
  simp only [map_add,map_smul,A,normal,radial,smul_zero,zero_add,smul_eq_mul,mul_one,mul_zero] at hh
  rw [hh,add_left_inj] at he
  refine Prod.ext hh (hi ?_)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (show τ • (A x.2 - A y.2) = 0 by
    rw [smul_sub,he,sub_self])).resolve_left ht)

end
end OnePatch.Physical.Geometry.Contour
