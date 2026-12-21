import JetBounds
import FullDirections

/-! Every smooth compactly supported cutoff has one finite, uniform
bound on the directional derivatives of any prescribed finite order. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Metric Topology
open scoped ContDiff ENat
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : Coef X} {v x : X} {n : ℕ}

theorem cell_partial_bound (hv : ‖v‖ ≤ 1) :
    ‖iteratedFDeriv ℝ n (dc v f).val x‖ ≤ ‖iteratedFDeriv ℝ (n+1) f.val x‖ := by
  let A := ContinuousLinearMap.apply ℝ ℂ v
  have hA : ‖A‖ ≤ 1 := by
    apply A.opNorm_le_bound zero_le_one
    intro z
    rw [one_mul]
    exact (z.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hs : ContDiff ℝ ∞ (fderiv ℝ f.val) := (coeff_smooth f).fderiv_right (by simp)
  change ‖iteratedFDeriv ℝ n (A ∘ fderiv ℝ f.val) x‖ ≤ _
  rw [A.iteratedFDeriv_comp_left hs.contDiffAt (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))]
  apply (A.norm_compContinuousMultilinearMap_le _).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_of_le_one_left (norm_nonneg _) hA

theorem cell_jet_of_bounds (hK : 0 ≤ K)
    (hB : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i f.val x‖ ≤ K) :
    Jet univ {v : X | ‖v‖ ≤ 1} n f K := by
  induction n generalizing f with
  | zero =>
    apply Jet.of_zero hK
    intro p _
    simpa only [norm_iteratedFDeriv_zero] using hB 0 le_rfl p
  | succ n ih =>
    apply Jet.of_succ hK
    · intro p _
      simpa only [norm_iteratedFDeriv_zero] using hB 0 (Nat.zero_le _) p
    intro y hy
    exact ih (fun i hi p => (cell_partial_bound hy).trans (hB _ (Nat.succ_le_succ hi) p))

theorem cell_fixed_jet (hf : HasCompactSupport f.val) (n : ℕ) :
    ∃ K : ℝ, Jet univ {v : X | ‖v‖ ≤ 1} n f K := by
  have h (i : ℕ) : ∃ R : ℝ, ∀ x, ‖iteratedFDeriv ℝ i f.val x‖ ≤ R := by
    have hs : HasCompactSupport (iteratedFDeriv ℝ i f.val) := hf.iteratedFDeriv i
    exact hs.exists_bound_of_continuous ((coeff_smooth f).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr (show (i : ℕ∞) ≤ ⊤ from le_top)))
  choose R hR using h
  let F := (Finset.range (n+1)).image R
  have hn : F.Nonempty := by unfold F; simp
  refine ⟨max 0 (F.max' hn),cell_jet_of_bounds (le_max_left _ _) ?_⟩
  intro j hj x
  have hm : R j ∈ F := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  exact (hR j x).trans ((Finset.le_max' _ _ hm).trans (le_max_right _ _))

end
end OnePatch.Physical.Geometry.Contour
