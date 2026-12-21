import IRExp
import IRInvariants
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

/-- The original hypotheses do not depend on the auxiliary complete
extension. The frame agrees on both sides. -/
theorem independence {ψ : ℝ × (E × E) → E × E}
    (H : GlobalFlow g φ) (J : GlobalFlow g ψ)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ) :
    (Escapes φ ↔ Escapes ψ) ∧ (ClosedNoConjugate φ ↔ ClosedNoConjugate ψ) ∧
      ∀ f : E → Tensor E, ZeroData φ f ↔ ZeroData ψ f :=
  ⟨⟨H.escapes J hσ hΓ,J.escapes H hσ hΓ⟩,
   ⟨H.noConjugate J hσ hΓ,J.noConjugate H hσ hΓ⟩,
   fun _ => ⟨H.zero J hσ hΓ,J.zero H hσ hΓ⟩⟩


end
end OnePatch.Physical.Geometry.Contour.RayBall
