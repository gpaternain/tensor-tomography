import IRIndependent
import IVLevi
namespace OnePatch.Physical.Geometry.Contour.RayBall
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray Glancing
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Frame E} {φ : ℝ × (E × E) → E × E} {R : ℝ}

variable {ρ : E → ℝ} {O : Set E} {z : E × E}

def flatSigma (_ : E) := ContinuousLinearMap.id ℝ E

def straight (y : ℝ × E × E) : E × E := (y.2.1 + y.1 • y.2.2,y.2.2)

theorem flat_smooth : ContDiff ℝ ∞ (flatSigma (E := E)) := contDiff_const

theorem flat_invertible (x : E) : (flatSigma x).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩

theorem straight_deriv (s : ℝ) (z : E × E) :
    HasDerivAt (fun t => straight (t,z)) (z.2,0) s := by
  have h := ((hasDerivAt_id' s).smul_const z.2).const_add z.1
  rw [one_smul] at h
  exact h.prodMk (hasDerivAt_const s z.2)

theorem straight_escape : Escapes (straight (E := E)) := by
  intro z hz hu
  rw [mem_closedBall,dist_zero_right] at hz
  have esc (t : ℝ) (ht : ‖t‖ = 3) : 1 < ‖(straight (t,z)).1‖ := by
    have h := norm_sub_le (z.1 + t • z.2) z.1
    rw [add_sub_cancel_left,norm_smul,ht,hu] at h
    change 1 < ‖z.1 + t • z.2‖
    linarith
  exact ⟨-3,3,by norm_num,by norm_num,esc _ (by norm_num),esc _ (by norm_num)⟩

theorem straight_exp (x : E) : expFlow straight x = fun w => x + w := by
  funext w
  by_cases h : w = 0
  · simp [expFlow,straight,h]
  · simp [expFlow,straight,smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem straight_noConjugate : ClosedNoConjugate (straight (E := E)) := by
  intro z _ _ t _ _
  have hd : HasFDerivAt (fun w => z.1 + w) (ContinuousLinearMap.id ℝ E) (t • z.2) :=
    (hasFDerivAt_id (𝕜 := ℝ) (t • z.2)).const_add z.1
  rw [straight_exp,hd.fderiv]
  exact flat_invertible z.1

variable [FiniteDimensional ℝ E]

theorem flat_connection (x v w : E) : (leviFrame flatSigma).Γ x v w = 0 := by
  apply ext_inner_left ℝ
  intro u
  rw [leviFrame_inner]
  have h : fderiv ℝ flatSigma x = 0 := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) x).fderiv
  simp [frameKoszul,frameBracket,h]

theorem flat_field (z : E × E) : geodesicField (leviFrame flatSigma) z = (z.2,0) := by
  simp only [geodesicField,flat_connection,neg_zero]
  rfl

theorem straight_flow : GlobalFlow (leviFrame flatSigma) (straight (E := E)) := by
  refine ⟨(contDiff_snd.fst.add (contDiff_fst.smul contDiff_snd.snd)).prodMk contDiff_snd.snd,
    ?_,fun _ _ => rfl,?_,?_⟩
  · intro z
    simp [straight]
  · intro t s z
    simp [straight,add_smul,add_assoc]
  · exact Eventually.of_forall fun _ _ z _ _ => Eventually.of_forall fun u => by
      rw [flat_field]
      exact straight_deriv u z


end
end OnePatch.Physical.Geometry.Contour.RayBall
