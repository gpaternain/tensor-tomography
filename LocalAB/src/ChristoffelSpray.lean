import SprayAssembly

/-! Realization of the rank-two projective geodesic spray by a finite list
of monomials. The bilinear map below is the negative Christoffel symbol.
No analyticity or symmetry of the coefficients is needed. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Filter Topology Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Acceleration (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Space V → Space V →L[ℝ] Space V →L[ℝ] Space V

def diagonalAcceleration (Γ : Acceleration V) (x v : Space V) := Γ x v v

private theorem represent_field [FiniteDimensional ℝ V]
    {a₀ a₁ a₂ : Site V → Space V}
    (h₀ : ContDiff ℝ ∞ a₀) (h₁ : ContDiff ℝ ∞ a₁) (h₂ : ContDiff ℝ ∞ a₂) :
    Representable (fun p : Site V × ℝ =>
      let a := a₀ p.1 + p.2 • a₁ p.1 + p.2^2 • a₂ p.1
      (projectiveField p a,(a.1:ℂ))) := by
  let X₀ : Site V → Site V × ℝ := fun x =>
    (((1,0,x.2),(a₀ x).2.2 - (a₀ x).1 • x.2), (a₀ x).2.1)
  let X₁ : Site V → Site V × ℝ := fun x =>
    (((0,1,0),(a₁ x).2.2 - (a₁ x).1 • x.2), (a₁ x).2.1 - (a₀ x).1)
  let X₂ : Site V → Site V × ℝ := fun x =>
    ((0,(a₂ x).2.2 - (a₂ x).1 • x.2), (a₂ x).2.1 - (a₁ x).1)
  let X₃ : Site V → Site V × ℝ := fun x => (0,-(a₂ x).1)
  have hX₀ : ContDiff ℝ ∞ X₀ :=
    ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)).prodMk
      (h₀.snd.snd.sub (h₀.fst.smul contDiff_snd))).prodMk h₀.snd.fst
  have hX₁ : ContDiff ℝ ∞ X₁ :=
    (contDiff_const.prodMk (h₁.snd.snd.sub (h₁.fst.smul contDiff_snd))).prodMk
      (h₁.snd.fst.sub h₀.fst)
  have hX₂ : ContDiff ℝ ∞ X₂ :=
    (contDiff_const.prodMk (h₂.snd.snd.sub (h₂.fst.smul contDiff_snd))).prodMk
      (h₂.snd.fst.sub h₁.fst)
  have hX₃ : ContDiff ℝ ∞ X₃ := contDiff_const.prodMk h₂.fst.neg
  have hr := (((Representable.monomial 0 hX₀ h₀.fst).add
    (Representable.monomial 1 hX₁ h₁.fst)).add (Representable.monomial 2 hX₂ h₂.fst)).add
    (Representable.monomial 3 hX₃ (contDiff_const (c := (0 : ℝ))))
  convert hr using 1
  funext p
  ext <;> simp [projectiveField,X₀,X₁,X₂,X₃] <;> first | ring1 | module

theorem projective_spray [FiniteDimensional ℝ V] {Γ : Acceleration V}
    (hg : ContDiff ℝ ∞ Γ) (O : Set (Site V)) :
    ∃ (j : ℕ) (spray : Fin j → Monomial (Site V)),
      ProjectiveCoefficients spray O (diagonalAcceleration Γ) := by
  let u : Site V → Space V := fun x => (1,0,x.2)
  let v : Site V → Space V := fun _ => (0,1,0)
  have hu : ContDiff ℝ ∞ u := contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)
  have hv : ContDiff ℝ ∞ v := contDiff_const
  have hd := hg.comp (contDiff_fst (F := V))
  have hr := represent_field ((hd.clm_apply hu).clm_apply hu)
    (((hd.clm_apply hu).clm_apply hv).add ((hd.clm_apply hv).clm_apply hu))
    ((hd.clm_apply hv).clm_apply hv)
  obtain ⟨j,spray,hsp⟩ := hr.list
  refine ⟨j,spray,?_⟩
  intro x _ t
  have he : ((1,t,x.2) : Space V) = u x + t • v x := by ext <;> simp [u,v]
  have eq : diagonalAcceleration Γ x.1 (1,t,x.2) =
      Γ x.1 (u x) (u x) + t • (Γ x.1 (u x) (v x) + Γ x.1 (v x) (u x)) +
        t^2 • Γ x.1 (v x) (v x) := by
    rw [diagonalAcceleration,he]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    module
  dsimp only
  rw [eq]
  exact ⟨congrArg Prod.fst (hsp (x,t)),congrArg Prod.snd (hsp (x,t))⟩

theorem cone_spray [FiniteDimensional ℝ V] {Γ : Acceleration V}
    {B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}
    {F : Space V → ℝ × V → ℂ} {O : Set (Site V)}
    (ho : IsOpen O) (hp : 0 ∈ O) (hg : ContDiff ℝ ∞ Γ)
    (hc : ConeEquation O F (diagonalAcceleration Γ) B) :
    ∃ (j : ℕ) (spray : Fin j → Monomial (Site V)),
      (∀ z : ℝ, ∀ᶠ p in 𝓝 ((0 : Site V),z), (field spray p).1.1.1 = 1) ∧
        RealPDE spray O (affineLift F) := by
  obtain ⟨j,spray,h⟩ := projective_spray hg O
  exact ⟨j,spray,h.speed ho hp,RealPDE.of_cone h hc⟩

end
end OnePatch.Physical.Geometry.Contour
