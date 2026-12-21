import Boundary
import Elimination
import Mathlib.Analysis.NormedSpace.Connected

namespace OnePatch.Fibre
open Boundary Filter Set Topology
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

theorem connected (h : 1 < Module.rank ℝ E) : ConnectedSpace (Vel E) := by
  have hc := isConnected_sphere h (0 : E) (zero_le_one : (0:ℝ) ≤ 1)
  have he : Metric.sphere (0:E) 1 = {x : E | ‖x‖ = 1} := by
    ext x; simp only [Metric.mem_sphere,dist_zero_right,mem_setOf_eq]
  rw [he] at hc
  exact isConnected_iff_connectedSpace.mp hc

theorem analytic (a : E [×j]→L[ℝ] ℝ) : AnalyticOnNhd ℝ (diag a) univ := by
  let d : E →L[ℝ] (Fin j → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  intro x _
  exact a.analyticAt.comp (d.analyticAt x)

/-- A homogeneous polynomial is determined on a spherical germ.
First extend along rays using homogeneity, then use the analytic
identity theorem on the ambient vector space. -/
theorem determine (a b : E [×j]→L[ℝ] ℝ) (v : Vel E)
    (h : ∀ᶠ z in 𝓝 v, diag a z.val = diag b z.val) :
    diag a = diag b := by
  have hv : v.val ≠ 0 := fun he => zero_ne_one (by simpa only [he,norm_zero] using v.property)
  classical
  let f : E → Vel E := fun x => if hx : x ≠ 0 then direction x hx else v
  have ht : Tendsto f (𝓝 v.val) (𝓝 v) := by
    apply tendsto_subtype_rng.mpr
    have hm : ContinuousAt (fun x : E => ‖x‖⁻¹ • x) v.val :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
    have hl : Tendsto (fun x : E => ‖x‖⁻¹ • x) (𝓝 v.val) (𝓝 v.val) := by
      have he := hm.tendsto
      simpa only [v.property,inv_one,one_smul] using he
    apply hl.congr'
    filter_upwards [continuousAt_id.eventually_ne hv] with x hx
    simp only [f,dif_pos (show x ≠ 0 from hx)]
    rfl
  apply (analytic a).eq_of_eventuallyEq (analytic b) (z₀ := v.val)
  filter_upwards [ht.eventually h, continuousAt_id.eventually_ne hv] with x hx hn
  simp only [f,dif_pos (show x ≠ 0 from hn)] at hx
  change diag a (‖x‖⁻¹ • x) = diag b (‖x‖⁻¹ • x) at hx
  rw [diag_smul,diag_smul,smul_eq_mul,smul_eq_mul] at hx
  exact mul_left_cancel₀ (pow_ne_zero j (inv_ne_zero (norm_ne_zero_iff.mpr hn))) hx

/-- Polynomial traces in a fixed orthonormal trivialization. -/
def fields (X E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) :
    Set (X × Vel E → ℝ) :=
  {a | ∀ x, ∃ b : E [×j]→L[ℝ] ℝ, ∀ v : Vel E, a (x,v) = diag b v.val}

theorem unique {X : Type} : Geometry.FibreUnique (fields X E j) := by
  intro a ha b hb x v h u
  obtain ⟨a',ha'⟩ := ha x
  obtain ⟨b',hb'⟩ := hb x
  have hh := determine a' b' v (h.mono fun z hz => (ha' z).symm.trans (hz.trans (hb' z)))
  rw [ha',hb',hh]

end
end OnePatch.Fibre

