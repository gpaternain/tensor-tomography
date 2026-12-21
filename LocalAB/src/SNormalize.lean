import SBase

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Midpoint OnePatch.Angular.Calculus.Realization
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace SprayPatch

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem split_deriv {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : ℝ → P × Q} {v : P × Q} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t ∧ HasDerivAt (fun s => (f s).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ P Q).hasFDerivAt.comp_hasDerivAt t h,
   (ContinuousLinearMap.snd ℝ P Q).hasFDerivAt.comp_hasDerivAt t h⟩

theorem normalize_derivative {A : Acceleration Z} {x : ℝ → Space Z × Space Z}
    {t : ℝ} (hd : HasDerivAt x ((x t).2, A (x t).1 (x t).2 (x t).2) t)
    (hn : (x t).2.2.1 ≠ 0) :
    HasDerivAt (normalize ∘ x) ((x t).2.2.1 • field A (normalize (x t))) t := by
  obtain ⟨h,h'⟩ := split_deriv hd
  obtain ⟨hu,hv⟩ := split_deriv h'
  obtain ⟨hs,hz⟩ := split_deriv hv
  let k := (x t).2.2.1
  let q := (normalize (x t)).2
  let a := A (x t).1 (x t).2 (x t).2
  have hvq : dir q = k⁻¹ • (x t).2 := by
    ext <;> simp [dir,q,k,normalize,hn]
  have he : A (x t).1 (dir q) (dir q) = k⁻¹ • k⁻¹ • a := by
    simp only [hvq,map_smul,ContinuousLinearMap.smul_apply]; rfl
  have he' : k • turn A (normalize (x t)) =
      k⁻¹ • (a.1,a.2.2) + (-a.2.1 / k^2) • ((x t).2.1,(x t).2.2.2) := by
    unfold turn
    simp only [show (normalize (x t)).1 = (x t).1 from rfl,he,
      show (normalize (x t)).2 = q from rfl,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    change k • (k⁻¹ • k⁻¹ • (a.1,a.2.2) - (k⁻¹ * (k⁻¹ * a.2.1)) •
      (k⁻¹ • ((x t).2.1,(x t).2.2.2))) = _
    rw [smul_sub, smul_inv_smul₀ hn,smul_smul,smul_smul,sub_eq_add_neg,← neg_smul]
    congr 2
    field_simp
    ring
  have hb : (x t).2 = k • dir q := by rw [hvq,smul_inv_smul₀ hn]
  change HasDerivAt _ (k • dir q,k • turn A (normalize (x t))) t
  rw [← hb,he']
  exact h.prodMk ((hs.inv hn).smul (hu.prodMk hz))

end SprayPatch

end
end OnePatch.Physical.Geometry.Contour
