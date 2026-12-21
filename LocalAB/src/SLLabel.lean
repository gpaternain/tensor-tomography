import PMThree
import FlowEvolution
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Metric Topology Function
open OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

/-- The time-zero data identify points at each fixed time.  Only the
invariance of the data is local, as the cutoff need not match the original
field away from the chart centre. -/
theorem local_spray_label {ι : Type} (R : LocalSpray Plane ι) (ε : ℝ)
    (ivp : SmoothIVP (Plane × Plane)) :
    ∃ L : ((ℝ × Plane) × Plane) → Plane × Plane, ContDiff ℝ ∞ L ∧ L 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, fderiv ℝ L z (R.field ε z) = 0) ∧
      ∀ z w, z.1.1 = w.1.1 → L z = L w → z = w := by
  let H := fun z : ℝ × (Plane × Plane) => (z.2.2, R.g ε (z.1,z.2.1) z.2.2)
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_snd.snd.prodMk ?_
    unfold LocalSpray.g
    refine ContDiff.sum fun i _ => ?_
    exact ((contDiff_const.mul ((R.smooth i).comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd.fst)))).mul
        ((R.shape i).smooth.comp contDiff_snd.snd)).smul contDiff_const
  let ψ : ContDiffBump (0 : ℝ × (Plane × Plane)) := ⟨1,2,by norm_num,by norm_num⟩
  let G := fun z => ψ z • H z
  have hG : ContDiff ℝ ∞ G := ψ.contDiff.smul hH
  have hk : HasCompactSupport G := ψ.hasCompactSupport.smul_right
  obtain ⟨Φ,hΦ,he,hd⟩ := ivp G hG hk
  have hi := ivp_inversion hG hk he hd
  let L := fun z : (ℝ × Plane) × Plane => Φ (z.1.1,0,z.1.2,z.2)
  have hl : ContDiff ℝ ∞ L :=
    hΦ.comp (contDiff_fst.fst.prodMk (contDiff_const.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))
  let P := fun (s : ℝ) (a : Plane × Plane) => ((s,(Φ (0,s,a)).1),(Φ (0,s,a)).2)
  have hpl (z : (ℝ × Plane) × Plane) : P z.1.1 (L z) = z := by
    dsimp only [P,L]
    rw [hi]
  have hlp (s : ℝ) (a : Plane × Plane) : L (P s a) = a := hi 0 s a
  refine ⟨L,hl,he 0 0,?_,?_⟩
  · have hp : Continuous (fun z : (ℝ × Plane) × Plane => (z.1.1,z.1.2,z.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    filter_upwards [(hp.tendsto 0).eventually ψ.eventuallyEq_one] with z hz
    have h' := hd 0 (L z) z.1.1
    have ht : Φ (0,z.1.1,L z) = (z.1.2,z.2) := hi z.1.1 0 _
    rw [ht] at h'
    change HasDerivAt _ (ψ (z.1.1,z.1.2,z.2) • H (z.1.1,z.1.2,z.2)) _ at h'
    change ψ (z.1.1,z.1.2,z.2) = 1 at hz
    rw [hz,one_smul] at h'
    have h₁ := (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt z.1.1 h'
    have h₂ := (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt.comp_hasDerivAt z.1.1 h'
    have hP : HasDerivAt (fun t => P t (L z)) (R.field ε z) z.1.1 :=
      ((hasDerivAt_id' z.1.1).prodMk h₁).prodMk h₂
    have hx := ((hl.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq z.1.1 hP (hpl z).symm)
    have hy : HasDerivAt (L ∘ fun t => P t (L z)) 0 z.1.1 := by
      apply (hasDerivAt_const z.1.1 (L z)).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => hlp t (L z)
    exact hx.unique hy
  · intro z w ht heq
    exact (hpl z).symm.trans ((congrArg₂ P ht heq).trans (hpl w))

end
end OnePatch.Physical.Geometry.Contour
