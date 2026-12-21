import Horizontal
import Window

/-! A frequency window gives compact support in the dual variable.
The original test controls the support in the base, and differentiation
in base directions commutes with the windowed Fourier transform. -/
namespace OnePatch.Physical.Geometry.Frequency
open Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} {f : E × ℝ → ℂ}

def probe (f : E × ℝ → ℂ) (n : ℕ) (p : E × ℝ) :=
  window n p.2 * hat f p.1 p.2

theorem probe_test (hf : Transport.Test (O ×ˢ univ) f) (n : ℕ) :
    Transport.Test (O ×ˢ univ) (probe f n) := by
  obtain ⟨K,hsub,hK,hz⟩ := hf.2
  refine ⟨((window_smooth n).comp contDiff_snd).mul (hat_smooth hf),
    (Prod.fst '' K) ×ˢ tsupport (window n),prod_mono ?_ (subset_univ _),
    (hK.image continuous_fst).prod (window_compact n).isCompact,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hsub hp).1
  · intro p hp
    by_cases hx : p.1 ∈ Prod.fst '' K
    · have hη : window n p.2 = 0 := by
        by_contra h
        exact hp ⟨hx,subset_tsupport _ h⟩
      rw [probe,hη,zero_mul]
    · have he (t : ℝ) : f (p.1,t) = 0 :=
        hz _ (fun h => hx ⟨(p.1,t),h,rfl⟩)
      simp only [probe,hat,Gaussian.test,he,mul_zero,MeasureTheory.integral_zero]

theorem probe_horizontal (hf : Transport.Test (O ×ˢ univ) f)
    (n : ℕ) (p : E × ℝ) (v : E) :
    fderiv ℝ (probe f n) p (v,0) =
      probe (fun x => fderiv ℝ f x (v,0)) n p := by
  obtain ⟨x,η⟩ := p
  have h := hasFDerivAt_prodMk_left (𝕜 := ℝ) x η
  have h₁ := ((contDiff_infty_iff_fderiv.mp (probe_test hf n).1).1 (x,η)).hasFDerivAt.comp x h
  have h₂ := (((contDiff_infty_iff_fderiv.mp (hat_smooth hf)).1 (x,η)).hasFDerivAt.comp x h)
  have h₃ : HasFDerivAt (fun y => hat f y η) (fderiv ℝ (fun y => hat f y η) x) x :=
    h₂.differentiableAt.hasFDerivAt
  change _ = window n η * hat (fun p => fderiv ℝ f p (v,0)) x η
  rw [← horizontal hf]
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) (h₁.unique (h₃.const_mul (window n η)))

end
end OnePatch.Physical.Geometry.Frequency
