import ContactBaseChart
import MarkedTransport

/-! Transport on the actual image of the unit sphere in adapted coordinates. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {w : E × V → ℝ} {p : E × V} {s : E → ℝ}
    {C : ContactChart Z c.ev p s}

namespace FrameTransport
variable (T : FrameTransport c w)

/-- Unpermuted velocity map in (s,y,z) coordinates. -/
def matrix (χ : E → Space Z) (x : E) : E →L[ℝ] Space Z :=
  (fderiv ℝ χ x).comp (T.g.σ x)

def forward (χ : E → Space Z) (z : E × V) : Space Z × Space Z :=
  (χ z.1,T.matrix χ z.1 (c.θ z.2).val)

/-- Negative Christoffel symbol with its two inputs in the original frame. -/
def acceleration (χ : E → Space Z) (x u v : E) : Space Z :=
  fderiv ℝ (T.matrix χ) x (T.g.σ x u) v - T.matrix χ x (T.g.Γ x u v)

theorem forward_derivative {χ : E → Space Z} {z : E × V}
    (hχ : ContDiffAt ℝ ∞ χ z.1) (hσ : ContDiffAt ℝ ∞ T.g.σ z.1) :
    DifferentiableAt ℝ (T.forward χ) z ∧
    fderiv ℝ (T.forward χ) z (T.X z) =
      ((T.forward χ z).2,T.acceleration χ z.1 (c.θ z.2).val (c.θ z.2).val) := by
  have hm : DifferentiableAt ℝ (T.matrix χ) z.1 :=
    ((hχ.fderiv_right (m := ∞) (by simp)).clm_comp hσ).differentiableAt (by simp)
  have h := ((hχ.differentiableAt (by simp)).hasFDerivAt.comp z hasFDerivAt_fst).prodMk
    ((hm.hasFDerivAt.comp z hasFDerivAt_fst).clm_apply
      ((c.analytic z.2 (mem_univ _)).differentiableAt.hasFDerivAt.comp z hasFDerivAt_snd))
  refine ⟨h.differentiableAt,?_⟩
  change HasFDerivAt (T.forward χ) _ z at h
  rw [h.fderiv]
  change (fderiv ℝ χ z.1 (T.X z).1,
    T.matrix χ z.1 (fderiv ℝ (fun v => (c.θ v).val) z.2 (T.X z).2) +
    fderiv ℝ (T.matrix χ) z.1 (T.X z).1 (c.θ z.2).val) = _
  rw [T.turn,T.base,map_neg,add_comm,← sub_eq_add_neg]
  rfl

/-- No regularity of the inverse velocity chart enters here. -/
theorem cone_value (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E) :
    (coneLift (C.difference w a) ∘ T.forward C.χ) =ᶠ[𝓝 p]
      (fun z => ((w z - c.trace a z : ℝ) : ℂ)) := by
  filter_upwards [C.inverse] with z hz
  have he : T.forward C.χ z = (C.χ z.1,(C.v z).2.1,(C.v z).1,(C.v z).2.2) := by
    rw [h.frame]
    rfl
  rw [Function.comp_apply,he]
  simp only [coneLift,Laurent.extend,ContactChart.difference,hz.1,hz.2.1]
  change ((C.v z).1 ^ ((2 : ℤ)-1)) •
    ((C.scale (C.χ z.1,(C.v z).1⁻¹ • (C.v z).2) * (w z - c.trace a z) : ℝ) : ℂ) = _
  have e := congrArg Complex.ofReal hz.2.2
  rw [Complex.ofReal_mul,Complex.ofReal_one] at e
  norm_num [Complex.real_smul,← mul_assoc,e]

/-- Transport of the normalized difference along the actual velocity
image. Differentiability of the cone is only used on that image. -/
theorem cone_motion (h : ContactChart.Adapted c p s T.g.σ C) (a : E → Form E)
    (ha : ContDiff ℝ ∞ a)
    (hσ : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ T.g.σ x) :
    ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ (coneLift (C.difference w a)) (T.forward C.χ z) →
      fderiv ℝ (coneLift (C.difference w a)) (T.forward C.χ z)
        ((T.forward C.χ z).2,T.acceleration C.χ z.1 (c.θ z.2).val (c.θ z.2).val) =
      ((diag (T.f z.1) (c.θ z.2).val - cov T.g a z.1 (c.θ z.2).val (c.θ z.2).val : ℝ) : ℂ) := by
  filter_upwards [eventually_eventually_nhds.mpr (T.cone_value h a),
    (continuousAt_fst (p := p)).tendsto.eventually C.smooth,
    (continuousAt_fst (p := p)).tendsto.eventually hσ] with z he hχ hs
  intro hd
  obtain ⟨hf,hv⟩ := T.forward_derivative (z := z) hχ hs
  have h₁ := hd.hasFDerivAt.comp z hf.hasFDerivAt
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp z
    ((T.smooth z).hasFDerivAt.sub (T.chain a ha z).1.hasFDerivAt)
  have h₃ := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq he)) (T.X z)
  rw [← hv,← (T.chain a ha z).2,← T.equation]
  exact h₃

end FrameTransport
end
end OnePatch.Physical.Geometry.Contour
