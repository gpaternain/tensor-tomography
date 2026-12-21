import KTailBase

/-! Recover the full homogeneous equation before changing denominator.
The lift has degree k, so radial differentiation contributes k. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric SprayPatch SprayPatchND
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 175000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {F : Space V → ℝ × V → ℂ} {r : ℝ}
    {Γ : Acceleration V} {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ}

theorem degreeCone_equation {z : Space V × Space V}
    (hn : z.2.2.1 ≠ 0) (hs : DifferentiableAt ℝ (uncurry F) (SprayPatch.normalize z))
    (he : tensorPDE (k+1) Γ F B (SprayPatch.normalize z)) :
    DifferentiableAt ℝ (degreeCone k F) z ∧
    fderiv ℝ (degreeCone k F) z (z.2,diagonalAcceleration Γ z.1 z.2) =
      B z.1 (fun _ => z.2) := by
  have ht : DifferentiableAt ℝ (fun w : Space V × Space V => w.2.2.1) z :=
    differentiableAt_snd.snd.fst
  have hq : DifferentiableAt ℝ SprayPatch.normalize z :=
    differentiableAt_fst.prodMk ((ht.inv hn).smul
      (differentiableAt_snd.fst.prodMk differentiableAt_snd.snd.snd))
  have hd : DifferentiableAt ℝ (degreeCone k F) z :=
    (((Complex.ofRealCLM.differentiableAt.comp z ht).pow k).mul (hs.comp z hq))
  refine ⟨hd,?_⟩
  let v := (z.2,diagonalAcceleration Γ z.1 z.2)
  let x := fun t : ℝ => z + t • v
  have hx : HasDerivAt x v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have h0 : x 0 = z := by simp [x]
  have hv : HasDerivAt x ((x 0).2,Γ (x 0).1 (x 0).2 (x 0).2) 0 := by
    rw [h0]
    exact hx
  have hD := weighted_derivative hv (by rw [h0]; exact hn) k (F := F) (by rw [h0]; exact hs)
  rw [h0] at hD
  have hD' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hx h0.symm
  have eq := hD'.unique hD
  simp only [tensorPDE,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
    Complex.ofReal_mul,Complex.ofReal_natCast] at he
  have he' : fderiv ℝ (uncurry F) (SprayPatch.normalize z) (field Γ (SprayPatch.normalize z)) +
      ((k : ℂ) * (speed Γ (SprayPatch.normalize z) : ℂ)) * uncurry F (SprayPatch.normalize z) =
      B z.1 (fun _ => dir (SprayPatch.normalize z).2) := he
  rw [eq,he']
  have hB := OnePatch.Boundary.diag_smul (B z.1) z.2.2.1 (dir (SprayPatch.normalize z).2)
  rw [dir_normalize hn,Complex.real_smul,Complex.ofReal_pow] at hB
  exact hB.symm

theorem degreeCone_euler {z : Space V × Space V}
    (hd : DifferentiableAt ℝ (degreeCone k F) z) :
    fderiv ℝ (degreeCone k F) z (0,z.2) = (k:ℂ) * degreeCone k F z := by
  have he : (fun s : ℝ => degreeCone k F (z.1,s • z.2)) =ᶠ[𝓝 1]
      fun s => s^k • degreeCone k F z := by
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1:ℝ) ≠ 0)] with s hs
    have hn : SprayPatch.normalize (z.1,s • z.2) = SprayPatch.normalize z := by
      change (z.1,(s*z.2.2.1)⁻¹ • (s • (z.2.1,z.2.2.2))) = _
      rw [mul_inv_rev,mul_smul,inv_smul_smul₀ hs]
      rfl
    rw [degreeCone,hn,degreeCone,Complex.real_smul,Complex.ofReal_pow]
    change ((↑(s*z.2.2.1) : ℂ)^k) * _ = _
    rw [Complex.ofReal_mul,mul_pow,mul_assoc]
  have hv : HasDerivAt (fun s : ℝ => (z.1,s • z.2)) (0,z.2) 1 := by
    simpa using (hasDerivAt_const (1:ℝ) z.1).prodMk ((hasDerivAt_id' (1:ℝ)).smul_const z.2)
  have hg : HasDerivAt (fun s : ℝ => s^k • degreeCone k F z) ((k:ℂ) * degreeCone k F z) 1 := by
    simpa [Complex.real_smul] using ((hasDerivAt_id' (1:ℝ)).pow k).smul_const (degreeCone k F z)
  have h := hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hv (by simp)
  exact h.unique (hg.congr_of_eventuallyEq he)

end
end OnePatch.Physical.Geometry.Contour

