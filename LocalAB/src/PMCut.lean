import MPHSchwartz
import RWindow

/-! A Schwartz function in a projection, cut off in the missing coordinate. -/
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function Module Real OnePatch.Packets
open scoped RealInnerProductSpace ContDiff Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6200

variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem cutoff_projection (F : 𝓢(D,ℂ)) (L : X →L[ℝ] ℝ) (P : X →L[ℝ] D)
    (hl : ∀ x, ‖x‖ ≤ max ‖L x‖ ‖P x‖) :
    ∃ H : 𝓢(X,ℂ), ∀ x, H x = collar (L x) • F (P x) := by
  let f := fun x => collar (L x)
  let g := F ∘ P
  let B : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hf : HasTemperateGrowth f := temp_cut collar.contDiff collar.hasCompactSupport L
  have hg : ContDiff ℝ ∞ g := F.smooth'.comp P.contDiff
  let U := fun x => B (f x) (g x)
  have hu : ContDiff ℝ ∞ U := B.isBoundedBilinearMap.contDiff.comp (hf.1.prodMk hg)
  refine ⟨⟨U,hu,?_⟩,fun _ => rfl⟩
  intro k n
  obtain ⟨l,A,ha,hf'⟩ := hf.norm_iteratedFDeriv_le_uniform_aux n
  let M : ℝ := 2^(k+l) * (Finset.Iic (k+l,n)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  let C := ‖B‖ * ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * A * (M * 2^l * ‖P‖^(n-i))
  refine ⟨max C 0,fun x => ?_⟩
  by_cases hx : ‖L x‖ ≤ 1
  · have h := hl x
    have he : ‖x‖ ≤ 1+‖P x‖ :=
      h.trans (max_le (hx.trans (by simp)) (le_add_of_nonneg_left zero_le_one))
    have he' : 1+‖x‖ ≤ 2*(1+‖P x‖) := by linarith [norm_nonneg (P x)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg x (n := n) (mod_cast le_top))
      (pow_nonneg (norm_nonneg x) k)) ?_
    refine le_trans ?_ (le_max_left _ _)
    unfold C
    rw [mul_left_comm,Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hu' : ‖iteratedFDeriv ℝ (n-i) g x‖ ≤
        ‖iteratedFDeriv ℝ (n-i) F (P x)‖ * ‖P‖^(n-i) := by
      unfold g
      have hc : ContDiff ℝ (↑(n-i) : WithTop ℕ∞) (⇑F) := F.smooth ((n-i : ℕ) : ℕ∞)
      rw [ContinuousLinearMap.iteratedFDeriv_comp_right P (f := ⇑F) hc x (i := n-i) le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq
        (by simp)
    have ht : (1 + ‖P x‖) ^ (k+l) * ‖iteratedFDeriv ℝ (n-i) F (P x)‖ ≤ M :=
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k+l,n))
        le_rfl (Nat.sub_le ..) F (P x)
    calc
      _ ≤ (1+‖P x‖)^k * ((n.choose i:ℝ) * (A * (2*(1+‖P x‖))^l) *
          (‖iteratedFDeriv ℝ (n-i) F (P x)‖ * ‖P‖^(n-i))) := by
        have hm := (hf' i hi' x).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) he' l) ha)
        gcongr
      _ = (n.choose i:ℝ) * A * (((1+‖P x‖)^(k+l) *
          ‖iteratedFDeriv ℝ (n-i) F (P x)‖) * 2^l * ‖P‖^(n-i)) := by
        rw [pow_add,mul_pow]; ring
      _ ≤ (n.choose i:ℝ) * A * (M * 2^l * ‖P‖^(n-i)) := by gcongr
  · have hs : tsupport U ⊆ {x | ‖L x‖ ≤ 1} := by
      refine closure_minimal ?_ (isClosed_le L.continuous.norm continuous_const)
      intro z hz
      change ‖L z‖ ≤ 1
      apply le_of_not_gt
      intro hn
      have eq : collar (L z) = 0 := collar.zero_of_le_dist (by
        rw [dist_zero_right]; exact (show collar.rOut ≤ 1 by norm_num [collar]).trans hn.le)
      exact hz (by simp [U,f,eq])
    have h0 : iteratedFDeriv ℝ n U x = 0 :=
      by_contra fun hn => hx (hs (support_iteratedFDeriv_subset n hn))
    rw [h0,norm_zero,mul_zero]
    exact le_max_right _ _

end
end OnePatch.Angular.Calculus.Realization
