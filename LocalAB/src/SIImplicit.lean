import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.Algebra.Order.Floor
namespace OnePatch.Physical.Geometry.Contour.IVP
open Set Filter Metric Topology Function MeasureTheory
open scoped ContDiff NNReal Nat
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {P B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private theorem invertible_block (D : P × B →L[ℝ] B) (K : ℝ≥0) (hk : K < 1)
    (hd : ∀ x, ‖D (0,x)‖ ≤ (K:ℝ) * ‖x‖) :
    Bijective (fun z : P × B => (z.1,z.2 - D z)) := by
  have hc (p : P) (y : B) : ContractingWith K (fun x => D (p,x) + y) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_add_right, dist_eq_norm, ← map_sub, dist_eq_norm]
    simpa only [Prod.mk_sub_mk, sub_self] using hd (u-v)
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    change (p,u - D (p,u)) = (q,v - D (q,v)) at h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    refine Prod.ext rfl ((hc p (u - D (p,u))).fixedPoint_unique' ?_ ?_)
    · exact add_sub_cancel _ _
    · rw [he]
      exact add_sub_cancel _ _
  · rintro ⟨p,y⟩
    obtain ⟨x,hx⟩ : ∃ x, D (p,x) + y = x := ⟨_,(hc p y).fixedPoint_isFixedPt⟩
    exact ⟨(p,x), Prod.ext rfl (sub_eq_of_eq_add' hx.symm)⟩

variable [CompleteSpace P]

/-- Smooth dependence for a parameterized map that contracts after iteration,
with a uniform choice of iterate on a neighbourhood of each parameter. -/
theorem smooth_fixed_point (F : P × B → B) (hF : ContDiff ℝ ∞ F)
    (hc : ∀ p : P, ∃ (N : ℕ) (K : ℝ≥0), ∀ᶠ q in 𝓝 p,
      ContractingWith K (fun b => F (q,b))^[N]) :
    ∃ ψ : P → B, ContDiff ℝ ∞ ψ ∧ ∀ p, F (p,ψ p) = ψ p := by
  have ex (p : P) : ∃ b : B, IsFixedPt (fun x => F (p,x)) b := by
    obtain ⟨N,K,h⟩ := hc p
    exact ⟨_,h.self_of_nhds.isFixedPt_fixedPoint_iterate⟩
  choose ψ hψ using ex
  refine ⟨ψ,contDiff_iff_contDiffAt.mpr ?_,hψ⟩
  intro p
  obtain ⟨N,K,hK⟩ := hc p
  let T : P × B → B := fun z => (fun b => F (z.1,b))^[N] z.2
  have hT : ContDiff ℝ ∞ T := by
    suffices h : ∀ n : ℕ, ContDiff ℝ ∞ (fun z : P × B => (fun b => F (z.1,b))^[n] z.2) from h N
    intro n
    induction n with
    | zero => exact contDiff_snd
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact hF.comp (contDiff_fst.prodMk ih)
  let z := (p,ψ p)
  let D := fderiv ℝ T z
  have hdT : HasFDerivAt T D z := (hT.differentiable (by simp) z).hasFDerivAt
  have hD : ∀ x, ‖D (0,x)‖ ≤ (K:ℝ) * ‖x‖ := by
    have h₁ := (hasFDerivAt_const (𝕜 := ℝ) p (ψ p)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (ψ p))
    have h₂ := hdT.comp (ψ p) h₁
    have h₃ := h₂.le_of_lipschitz (C := K) hK.self_of_nhds.2
    exact fun x => le_trans ((D.comp ((0 : B →L[ℝ] P).prod (ContinuousLinearMap.id ℝ B))).le_opNorm x)
      (mul_le_mul_of_nonneg_right h₃ (norm_nonneg x))
  let L := fun z : P × B => (z.1,z.2 - T z)
  let A := (ContinuousLinearMap.fst ℝ P B).prod (ContinuousLinearMap.snd ℝ P B - D)
  have hA : Bijective A := invertible_block D K hK.self_of_nhds.1 hD
  let e := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hA.1) (LinearMap.range_eq_top.mpr hA.2)
  have hL : ContDiffAt ℝ ∞ L z := (contDiff_fst.prodMk (contDiff_snd.sub hT)).contDiffAt
  have hdL : HasFDerivAt L (e : P × B →L[ℝ] P × B) z :=
    (ContinuousLinearMap.fst ℝ P B).hasFDerivAt.prodMk
      ((ContinuousLinearMap.snd ℝ P B).hasFDerivAt.sub hdT)
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let J := hL.localInverse hdL hn
  have hz : L z = (p,0) := Prod.ext rfl (sub_eq_zero.mpr ((hψ p).iterate N).symm)
  have hj : ContDiffAt ℝ ∞ J (p,0) := hz ▸ hL.to_localInverse hdL hn
  have hj' : ∀ᶠ y in 𝓝 (p,(0:B)), L (J y) = y :=
    hz ▸ (hL.hasStrictFDerivAt' hdL hn).eventually_right_inverse
  let ι := fun q : P => (q,(0:B))
  have hi : ContDiffAt ℝ ∞ ι p := contDiffAt_id.prodMk contDiffAt_const
  refine ((hj.comp p hi).snd).congr_of_eventuallyEq ?_
  filter_upwards [hK, hi.continuousAt.tendsto.eventually hj'] with q hq he
  let y := J (ι q)
  change ψ q = y.2
  refine hq.fixedPoint_unique' ((hψ q).iterate N) ?_
  have hf : y.1 = q := congrArg Prod.fst he
  have hs : y.2 - T y = 0 := congrArg Prod.snd he
  change T (q,y.2) = y.2
  rw [← hf]
  exact (sub_eq_zero.mp hs).symm

end
end OnePatch.Physical.Geometry.Contour.IVP
