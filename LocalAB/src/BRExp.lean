import BRPolar

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : VelocityChart E V} {L : E × V → H} {p q : E × V} {τ : ℝ}


/-- A fixed-base family of nearby rays. The exponential map takes a
velocity expressed in the orthonormal frame at the initial point. -/
def ExponentialAt (θ : V → E) (T : E × V → ℝ) (L : E × V → H)
    (p q : E × V) (τ : ℝ) : Prop :=
  ∃ (F : ℝ × V → E × V) (exp : E → E),
    F (τ,p.2) = q ∧ DifferentiableAt ℝ F (τ,p.2) ∧
    DifferentiableAt ℝ exp (τ • θ p.2) ∧ (fderiv ℝ exp (τ • θ p.2)).IsInvertible ∧
    ∀ᶠ z in 𝓝 (τ,p.2), (T (F z),L (F z)) = (T (p.1,z.2) + z.1,L (p.1,z.2)) ∧
      (F z).1 = exp (z.1 • θ z.2)

theorem transverse_of_exp {θ : V → E} {T : E × V → ℝ}
    (hunit : ∀ v, ‖θ v‖ = 1) (hd : DifferentiableAt ℝ θ p.2)
    (hi : Injective (fderiv ℝ θ p.2)) (ht : τ ≠ 0)
    (hp : DifferentiableAt ℝ (fun z => (T z,L z)) p)
    (hq : DifferentiableAt ℝ (fun z => (T z,L z)) q)
    (hinv : (fderiv ℝ (fun z => (T z,L z)) q).IsInvertible)
    (h : ExponentialAt θ T L p q τ) :
    Transverse (fderiv ℝ L p) (fderiv ℝ L q) := by
  obtain ⟨F,exp,hF,df,de,hj,he⟩ := h
  let z := (τ,p.2)
  let j := fun a : ℝ × V => (p.1,a.2)
  let D := (0 : ℝ × V →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have dj : HasFDerivAt j D z := (hasFDerivAt_const _ _).prodMk hasFDerivAt_snd
  have d₁ := ((hp.fst.hasFDerivAt.comp z dj).add hasFDerivAt_fst).prodMk
    (hp.snd.hasFDerivAt.comp z dj)
  have hq' : HasFDerivAt (fun z => (T z,L z)) (fderiv ℝ (fun z => (T z,L z)) q) (F z) := by
    rw [show F z = q from hF]
    exact hq.hasFDerivAt
  have d₂ := hq'.comp z df.hasFDerivAt
  have eq := d₂.unique (d₁.congr_of_eventuallyEq (he.mono fun _ ha => ha.1))
  have dc := (hq.fst.hasFDerivAt.prodMk hq.snd.hasFDerivAt).fderiv
  obtain ⟨A,hA⟩ := hinv
  have inj : Injective (fderiv ℝ (fun z => (T z,L z)) q) := by rw [← hA]; exact A.injective
  intro v w hw
  let b := fderiv ℝ T q (0,w) - fderiv ℝ T p (0,v)
  have key : fderiv ℝ F z (b,v) = (0,w) := by
    apply inj
    have hh := DFunLike.congr_fun eq (b,v)
    change fderiv ℝ (fun z => (T z,L z)) q (fderiv ℝ F z (b,v)) =
      (fderiv ℝ T p (0,v) + b,fderiv ℝ L p (0,v)) at hh
    rw [hh,dc]
    change (_,_) = (fderiv ℝ T q (0,w),fderiv ℝ L q (0,w))
    exact Prod.ext (by dsimp only [b]; abel) hw
  let P := fun a : ℝ × V => a.1 • θ a.2
  have dp : DifferentiableAt ℝ P z :=
    differentiableAt_fst.smul (hd.comp z differentiableAt_snd)
  have base := df.hasFDerivAt.fst.unique
    ((de.hasFDerivAt.comp z dp.hasFDerivAt).congr_of_eventuallyEq (he.mono fun _ ha => ha.2))
  have eq0 := DFunLike.congr_fun base (b,v)
  change (fderiv ℝ F z (b,v)).1 = fderiv ℝ exp (τ • θ p.2) (fderiv ℝ P z (b,v)) at eq0
  rw [key] at eq0
  obtain ⟨J,hJ⟩ := hj
  have h0 : (b,v) = (0 : ℝ × V) := by
    apply polar_injective θ p.2 hunit hd hi ht
    apply J.injective
    change J (fderiv ℝ P z (b,v)) = J (fderiv ℝ P z 0)
    rw [map_zero,map_zero]
    rw [← hJ] at eq0
    exact eq0.symm
  rw [h0,map_zero] at key
  exact ⟨congrArg Prod.snd h0,(congrArg Prod.snd key).symm⟩

end
end OnePatch.Physical.Geometry.Contour
