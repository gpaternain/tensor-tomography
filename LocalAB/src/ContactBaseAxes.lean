import ChordAngular
import NormalizedChart

/-! Linear coordinates at a marked tangent direction. The transverse
space is arbitrary of the required finite dimension. -/
namespace OnePatch.Physical.Geometry.Contour.ContactChart
open OnePatch.RankTwo
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Split off a scalar coordinate together with its specified unit vector. -/
def splitAxis (D : Form E) (u : E) (h : D u = 1) :
    E ≃L[ℝ] ℝ × LinearMap.ker D.toLinearMap :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun x => (D x,⟨x - D x • u, by
      change D (x - D x • u) = 0
      simp [h]⟩)
    invFun := fun q => q.2.val + q.1 • u
    left_inv := by intro x; exact sub_add_cancel _ _
    right_inv := by
      rintro ⟨t,z⟩
      have hz : D z.val = 0 := z.property
      apply Prod.ext
      · simp [hz,h]
      · apply Subtype.ext
        simp [hz,h]
    map_add' := by
      intro x y
      apply Prod.ext
      · exact map_add D x y
      · apply Subtype.ext
        change x + y - D (x + y) • u = (x - D x • u) + (y - D y • u)
        rw [map_add,add_smul]
        abel
    map_smul' := by
      intro t x
      apply Prod.ext
      · exact map_smul D t x
      · apply Subtype.ext
        change t • x - D (t • x) • u = t • (x - D x • u)
        rw [map_smul,smul_sub,smul_smul,smul_eq_mul] }

theorem splitAxis_unit (D : Form E) (u : E) (h : D u = 1) :
    splitAxis D u h u = (1,0) := by
  apply Prod.ext h
  apply Subtype.ext
  change u - D u • u = 0
  rw [h,one_smul,sub_self]

/-- No adapted coframe is assumed. Pick one vector dual to ds, then
split off the prescribed tangent direction within ker ds. -/
theorem exists_axes (dim : Module.finrank ℝ E = 2 + Module.finrank ℝ Z)
    {D : Form E} (hn : D ≠ 0) {v : E} (hv : v ≠ 0) (ht : D v = 0) :
    ∃ A : E ≃L[ℝ] Space Z, (∀ x, (A x).1 = D x) ∧ A v = (0,1,0) := by
  obtain ⟨x,hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra! hz
    exact hn (ContinuousLinearMap.ext hz)
  let u := (D x)⁻¹ • x
  have hu : D u = 1 := by simp [u,inv_mul_cancel₀ hx]
  let K := LinearMap.ker D.toLinearMap
  let w : K := ⟨v,ht⟩
  have hw : w ≠ 0 := fun h => hv (congrArg Subtype.val h)
  obtain ⟨B,_,he⟩ := exists_dual_vector ℝ w hw
  let b : Form K := ‖w‖⁻¹ • B
  have hb : b w = 1 := by
    change ‖w‖⁻¹ * B w = 1
    rw [show B w = ‖w‖ from he,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  let L := LinearMap.ker b.toLinearMap
  let C := splitAxis D u hu
  let T := splitAxis b w hb
  have d₁ : Module.finrank ℝ E = 1 + Module.finrank ℝ K := by
    simpa only [Module.finrank_prod,Module.finrank_self] using C.toLinearEquiv.finrank_eq
  have d₂ : Module.finrank ℝ K = 1 + Module.finrank ℝ L := by
    simpa only [Module.finrank_prod,Module.finrank_self] using T.toLinearEquiv.finrank_eq
  let R : L ≃L[ℝ] Z := ContinuousLinearEquiv.ofFinrankEq (by omega)
  let I := ContinuousLinearEquiv.refl ℝ ℝ
  have hc : C v = (0,w) := by
    apply Prod.ext ht
    apply Subtype.ext
    change v - D v • u = v
    simp [ht]
  refine ⟨C.trans (I.prod (T.trans (I.prod R))),fun _ => rfl,?_⟩
  rw [ContinuousLinearEquiv.trans_apply,hc]
  change (0,(T w).1,R (T w).2) = (0,1,0)
  rw [show T w = (1,0) from splitAxis_unit b w hb]
  simp

end
end OnePatch.Physical.Geometry.Contour.ContactChart
