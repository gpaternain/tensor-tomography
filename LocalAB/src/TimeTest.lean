import Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Compactly supported tests in a product of a transverse space
and the time line. The projected support is uniform in the slice. -/
namespace OnePatch.Physical.Geometry
open Metric Set
open scoped ContDiff
noncomputable section

theorem compact_cutoff {T : ℝ} (ht : 0 < T) :
    ∃ χ : ℝ → ℂ, Transport.Test Set.univ χ ∧ ∀ t, |t| < 2*T → χ t = 1 := by
  let b : ContDiffBump (0:ℝ) := ⟨2*T,3*T,by positivity,by linarith⟩
  refine ⟨fun t => (b t : ℂ),⟨b.contDiff.continuousLinearMap_comp Complex.ofRealCLM,
    closedBall 0 (3*T),subset_univ _,isCompact_closedBall _ _,?_⟩,?_⟩
  · intro x hx
    dsimp only
    rw [b.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hx)),Complex.ofReal_zero]
  · intro x hx
    dsimp only
    rw [b.one_of_mem_closedBall,Complex.ofReal_one]
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    exact hx.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {V : Set ℝ} {g : E → ℂ} {ψ : ℝ → ℂ} {f : E × ℝ → ℂ}

theorem product_test (hg : Transport.Test U g) (hp : Transport.Test V ψ) :
    Transport.Test (U ×ˢ V) (fun p => g p.1 * ψ p.2) := by
  obtain ⟨hd,K,hK,hc,hz⟩ := hg
  obtain ⟨hd',J,hJ,hc',hz'⟩ := hp
  refine ⟨(hd.comp contDiff_fst).mul (hd'.comp contDiff_snd),K ×ˢ J,
    Set.prod_mono hK hJ,hc.prod hc',?_⟩
  intro p h
  dsimp only
  by_cases hp : p.1 ∈ K
  · rw [hz' _ (fun e => h ⟨hp,e⟩),mul_zero]
  · rw [hz _ hp,zero_mul]

theorem slice_test (hf : Transport.Test (U ×ˢ V) f) (x : E) :
    Transport.Test V (fun t => f (x,t)) := by
  obtain ⟨hd,K,hK,hc,hz⟩ := hf
  refine ⟨hd.comp (contDiff_const.prodMk contDiff_id),Prod.snd '' K,
    ?_,hc.image continuous_snd,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (hK hp).2
  · intro t ht
    exact hz _ fun hp => ht ⟨(x,t),hp,rfl⟩

end
end OnePatch.Physical.Geometry
