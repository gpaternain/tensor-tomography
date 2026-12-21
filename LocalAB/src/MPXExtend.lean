import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-! Extension of a bounded partial linear map on a Hilbert space. -/
namespace OnePatch.Midpoint
open Filter Set
noncomputable section
set_option maxHeartbeats 800000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extend_subspace (S : Submodule ℂ H) (f : S →L[ℂ] H) :
    ∃ P : H →L[ℂ] H, ∀ v : S, P v = f v := by
  let e : S →L[ℂ] S.topologicalClosure :=
    (Submodule.inclusion S.le_topologicalClosure).mkContinuous 1
      (fun x => by rw [one_mul]; exact le_rfl)
  have hi : Isometry e := fun _ _ => rfl
  have hd : DenseRange e := by
    intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    apply closure_mono (s := (S : Set H)) _ x.property
    intro v hv
    exact ⟨e ⟨v,hv⟩, mem_range_self _,rfl⟩
  letI : CompleteSpace S.topologicalClosure := S.isClosed_topologicalClosure.completeSpace_coe
  let F := f.extend e hd hi.isUniformInducing
  refine ⟨F.comp S.topologicalClosure.orthogonalProjection,fun v => ?_⟩
  change F (S.topologicalClosure.orthogonalProjection (e v)) = f v
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self]
  exact f.extend_eq e hd hi.isUniformInducing v

/-- A bounded linear relation defined on a possibly nonclosed subspace admits a
bounded extension. The norm estimate on differences ensures single-valuedness. -/
theorem extend_relation (R : H → H → Prop) (hz : R 0 0)
    (ha : ∀ {x y z w}, R x y → R z w → R (x+z) (y+w))
    (hs : ∀ a : ℂ, ∀ {x y}, R x y → R (a • x) (a • y))
    (C : ℝ) (hb : ∀ {x y}, R x y → ‖y‖ ≤ C * ‖x‖) :
    ∃ P : H →L[ℂ] H, ∀ {x y}, R x y → P x = y := by
  have hu {x y z : H} (h : R x y) (h' : R x z) : y = z := by
    have ht := hb (ha h (hs (-1) h'))
    simp only [neg_one_smul,add_neg_cancel,norm_zero,mul_zero] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [sub_eq_add_neg] using ht))
  let S : Submodule ℂ H := {
    carrier := {x | ∃ y, R x y}
    zero_mem' := ⟨0,hz⟩
    add_mem' := by rintro _ _ ⟨y,hy⟩ ⟨z,hz⟩; exact ⟨_,ha hy hz⟩
    smul_mem' := by rintro c _ ⟨y,hy⟩; exact ⟨_,hs c hy⟩ }
  choose f hf using (show ∀ x : S, ∃ y, R x y from fun x => x.property)
  let g : S →ₗ[ℂ] H := {
    toFun := f
    map_add' := fun x z => hu (hf _) (ha (hf x) (hf z))
    map_smul' := fun a x => hu (hf _) (hs a (hf x)) }
  obtain ⟨P,hP⟩ := extend_subspace S (g.mkContinuous C (fun x => hb (hf x)))
  refine ⟨P,?_⟩
  intro x y h
  exact (hP ⟨x,y,h⟩).trans (hu (hf _) h)

end
end OnePatch.Midpoint
