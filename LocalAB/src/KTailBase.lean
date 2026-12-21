import KScale
import KPath
import KTrace
import MarkedTransport

/-! In the first chart the slope denominator is the longitudinal component.
In the second it is the normal component. The tail corresponds to positive
large longitudinal velocity in the second chart. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric SprayPatch SprayPatchND
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 175000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {F : Space V → ℝ × V → ℂ} {r : ℝ}
    {Γ : Acceleration V} {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ}

def TensorMarkedEquation (k : ℕ) (r : ℝ) (F : Space V → ℝ × V → ℂ)
    (Γ : Acceleration V) (B : Space V → Space V [×(k+1)]→L[ℝ] ℂ) : Prop :=
  ∀ x ∈ ball (0 : Space V) r, ∀ᶠ q in 𝓝 (0 : ℝ × V),
    DifferentiableAt ℝ (uncurry F) (x,q) ∧ tensorPDE (k+1) Γ F B (x,q)

/-- Positive homogeneous extension in the full velocity space. -/
def degreeCone (k : ℕ) (F : Space V → ℝ × V → ℂ) (z : Space V × Space V) :=
  (z.2.2.1:ℂ)^k * uncurry F (SprayPatch.normalize z)

/-- The two charts agree on the real tail, with the power k. -/
theorem degreeTail_eq (k : ℕ) (F : Space V → ℝ × V → ℂ) (p : Site V × ℝ) :
    degreeTail k F p = degreeCone k F (p.1.1,1,p.2,p.1.2) := by
  simp [degreeTail,degreeCone,SprayPatch.normalize,Laurent.extend,Complex.real_smul,uncurry]

theorem TensorMarkedEquation.of_germ
    (hs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ (uncurry F) z)
    (he : ∀ᶠ z in 𝓝 0, tensorPDE (k+1) Γ F B z) :
    ∃ r, 0 < r ∧ TensorMarkedEquation k r F Γ B := by
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp (hs.and he)
  refine ⟨r,hr,?_⟩
  intro x hx
  filter_upwards [ball_mem_nhds (0 : ℝ × V) hr] with q hq
  have h : (x,q) ∈ ball (0 : Space V × (ℝ × V)) r := by
    simpa only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] using And.intro hx hq
  exact ⟨(hd h).1.differentiableAt (by simp),(hd h).2⟩

end
end OnePatch.Physical.Geometry.Contour

