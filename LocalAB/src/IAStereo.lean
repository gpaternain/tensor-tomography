import IAPole
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric
abbrev Angles := EuclideanSpace ℝ (Fin 2)


def sphereUnit : sphere (0:E) 1 ≃ₜ Vel E where
  toFun v := ⟨v.val,norm_eq_of_mem_sphere v⟩
  invFun v := ⟨v.val,mem_sphere_zero_iff_norm.mpr v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

variable [Fact (Module.finrank ℝ E = 2 + 1)] (p : Vel E)

def anglesFrom (v : E) : Angles :=
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  e (stereoToFun p.val v)

def anglesTo (a : Angles) : Vel E :=
  sphereUnit ((stereographic' 2 (sphereUnit.symm p)).symm a)

theorem angles_left (a : Angles) : anglesFrom p (anglesTo p a).val = a :=
  (stereographic' 2 (sphereUnit.symm p)).right_inv (by simp)

theorem angles_right {v : E} (hv : ‖v‖ = 1) (hne : v ≠ p.val) :
    (anglesTo p (anglesFrom p v)).val = v := by
  let w : sphere (0:E) 1 := ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
  have he : w ∈ (stereographic' 2 (sphereUnit.symm p)).source := by
    rw [stereographic'_source]
    exact fun h => hne (congrArg Subtype.val (Set.eq_of_mem_singleton h))
  exact congrArg Subtype.val ((stereographic' 2 (sphereUnit.symm p)).left_inv he)

theorem angles_avoid (a : Angles) : (anglesTo p a).val ≠ p.val := by
  have h := (stereographic' 2 (sphereUnit.symm p)).map_target (x := a) (by simp)
  rw [stereographic'_source] at h
  exact fun he => h (show (stereographic' 2 (sphereUnit.symm p)).symm a = sphereUnit.symm p from
    Subtype.ext he)

theorem angles_open : IsOpenEmbedding (anglesTo p) := by
  let e := (stereographic' 2 (sphereUnit.symm p)).symm
  have hU : e.source = univ := stereographic'_target _
  exact sphereUnit.isOpenEmbedding.comp (e.to_isOpenEmbedding hU)

theorem angles_analytic : ContDiff ℝ ω (fun a => (anglesTo p a).val) := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  exact (contDiff_stereoInvFunAux (v := p.val)).comp
    (((ℝ ∙ p.val)ᗮ.subtypeL).contDiff.comp e.symm.contDiff)

theorem angles_smooth {v : E} (hv : ‖v‖ = 1) (hne : v ≠ p.val) :
    ContDiffAt ℝ ∞ (anglesFrom p) v := by
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ)
    2 (ne_zero_of_mem_unit_sphere (sphereUnit.symm p))).repr
  have h : innerSL ℝ p.val v ≠ 1 := fun h =>
    hne ((inner_eq_one_iff_of_norm_one p.property hv).mp h).symm
  exact e.contDiff.contDiffAt.comp v (contDiffOn_stereoToFun.contDiffAt
    ((innerSL ℝ p.val).continuous.continuousAt.eventually_ne h))

def angularChart : VelocityChart E Angles where
  θ := anglesTo p
  chart := angles_open p
  analytic := (angles_analytic p).analyticOnNhd

end
end OnePatch.Physical.Geometry.Contour
