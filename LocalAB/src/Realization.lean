import TwoVariables
import OperatorCell

/-!
The uncut solution is defined on a larger box. Adjoint identities
are only needed on the smaller test space. The two spaces are related
by an isometry (zero extension in the application). This interface
requires an operator identity, not an estimate for the residual.
-/
namespace OnePatch.Realization
open Curvature Cutoff Perturbation Residual Real
noncomputable section
attribute [local instance] Perturbation.realSpace

variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CommRing R] [Algebra ℂ R] {M : R →ₐ[ℂ] Module.End ℂ E}
  {F S : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CommRing S] [Algebra ℂ S] {M' : S →ₐ[ℂ] Module.End ℂ F}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {ι α β γ κ ν ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
  [Fintype γ] [Fintype κ] [Fintype ν] [Fintype ξ]
  {s : Model.Frame ι M} {a : Coordinates ι M}
  {C δ q r d K C₁ C₀ m L lam N : ℝ}
  (p : OperatorData s a α β γ κ ν ξ C δ q) (b : Cutoff.Spray ι M')
  (ι₀ : E →ₗᵢ[ℂ] F) {Q W : Cutoff.Op F} {k : F} {χ : S}

def conjugates (W : Cutoff.Op F) : Prop :=
  ∀ (x : E) (y : F), ι₀ x = W y →
    ι₀ ((plus (s.U p.h + block p.f) (s.V p.h p.A p.φ + block p.g)) x) =
      W (b.operator p.h y)

theorem identify (hc : conjugates p b ι₀ W)
    (hw : (N : ℂ) • ι₀ p.w = W (M' χ k)) (hn : 0 < N) :
    ‖p.cell.P p.cell.w‖ = ‖W (b.operator p.h (M' χ k))‖ / N := by
  have he := hc ((N : ℂ) • p.w) (M' χ k) (by rw [map_smul,hw])
  rw [map_smul,map_smul] at he
  rw [eq_div_iff hn.ne', ← he, norm_smul, ι₀.norm_map, Complex.norm_real, Real.norm_of_nonneg hn.le, mul_comm]
  rfl

/-- The conclusion has the precise form used in Bridge.Localizes.
Only the real translates and the coarse complex bound are required
on the collar. The coercive cell is built from OperatorData. -/
theorem selected (hc : conjugates p b ι₀ W)
    (hw : (N : ℂ) • ι₀ p.w = W (M' χ k)) (hn : 0 < N)
    (hl : p.A / p.h = L) (hlam : 0 < lam)
    (w : Directions.Data b H Q (W k) p.h r d (m * exp (-5*lam*L)))
    (hs : p.h ≤ r) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hk : b.Supports Q χ K) (pc : b.Weight Q W p.h C₁) (hc₀ : b.Coeff W C₀)
    (he : M' χ (b.operator p.h k) = 0) (hlo : m * exp (-lam*L) ≤ N) :
    ∃ t : Combined.Cell E ι C δ q, t.A / t.h = L ∧
      ‖t.P t.w‖ ≤ factor ι C₀ K C₁ r d * t.h := by
  refine ⟨p.cell, hl, ?_⟩
  rw [identify p b ι₀ hc hw hn]
  have hu := Directions.normalized b w p.hh hs p.hmax hd hm hk pc hc₀ he hn hlo
  have hpos : 0 < L := hl ▸ div_pos p.ha p.hh
  change _ ≤ _ * p.h
  rw [mul_comm]
  apply hu.trans
  apply mul_le_of_le_one_right
  · have hp := p.hh
    have h₀ := hc₀.pos
    have h₁ := hk.pos
    unfold factor jetFactor Cutoff.Spray.constant
    positivity
  · rw [Real.exp_le_one_iff]
    nlinarith [mul_pos hlam hpos]

end
end OnePatch.Realization
