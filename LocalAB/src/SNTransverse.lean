import SNShooting
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Transversality of the two vertical images makes the derivative of the
time and angle endpoint map invertible. -/
namespace OnePatch.Physical.Geometry.Contour.TimeChart
open Filter Function Set Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : E × V → H} {p q : E × V}

private theorem recover (D : TimeChart κ q)
    (hr : ∀ᶠ y in 𝓝 (D.time q,κ q), (D.time (D.lift y),κ (D.lift y)) = y)
    (u : ℝ × H) :
    let v := fderiv ℝ D.lift (D.time q,κ q) u
    (fderiv ℝ D.time q v,fderiv ℝ κ q v) = u := by
  let G := fun z => (D.time z,κ z)
  have hd : DifferentiableAt ℝ G (D.lift (D.time q,κ q)) := by
    rw [D.base]
    exact D.clock.prodMk D.coord
  have e := differential_of_inverse D.smooth hd hr u
  rw [D.base] at e
  have dG : HasFDerivAt G ((fderiv ℝ D.time q).prod (fderiv ℝ κ q)) q :=
    D.clock.hasFDerivAt.prodMk D.coord.hasFDerivAt
  rw [dG.fderiv] at e
  exact e

/-- An infinitesimal change of travel time and angle with fixed endpoint
gives two vertical vectors with the same ray label differential. -/
private theorem endpoint_injective (C : TimeChart κ p) (D : TimeChart κ q) {τ : ℝ}
    (same : κ p = κ q) (elapsed : C.time p + τ = D.time q)
    (hr : ∀ᶠ y in 𝓝 (D.time q,κ q), (D.time (D.lift y), κ (D.lift y)) = y)
    (tr : ∀ a b : V, fderiv ℝ κ p (0,a) = fderiv ℝ κ q (0,b) → a = 0 ∧ b = 0) :
    Injective (fderiv ℝ (C.endpoint D) (τ,p.2)).toLinearMap := by
  let x := (τ,p.2)
  let ι := fun z : ℝ × V => (p.1,z.2)
  let L := (0 : (ℝ × V) →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have dι : HasFDerivAt ι L x := (hasFDerivAt_const p.1 x).prodMk hasFDerivAt_snd
  let F := fun z : ℝ × V => (C.time (ι z) + z.1,κ (ι z))
  let A := ((fderiv ℝ C.time p).comp L + ContinuousLinearMap.fst ℝ ℝ V).prod
    ((fderiv ℝ κ p).comp L)
  have dF : HasFDerivAt F A x :=
    ((C.clock.hasFDerivAt.comp x dι).add hasFDerivAt_fst).prodMk
      (C.coord.hasFDerivAt.comp x dι)
  have h0 : F x = (D.time q,κ q) := Prod.ext elapsed same
  let B := fderiv ℝ D.lift (D.time q,κ q)
  have dB : HasFDerivAt D.lift B (F x) := by rw [h0]; exact D.smooth.hasFDerivAt
  have dE : HasFDerivAt (C.endpoint D) ((ContinuousLinearMap.fst ℝ E V).comp (B.comp A)) x :=
    (dB.comp x dF).fst
  rw [dE.fderiv,← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨r,a⟩ ha
  change (B (A (r,a))).1 = 0 at ha
  let b := (B (A (r,a))).2
  have hb : B (A (r,a)) = (0,b) := Prod.ext ha rfl
  have h : (fderiv ℝ D.time q (B (A (r,a))),fderiv ℝ κ q (B (A (r,a)))) =
      (fderiv ℝ C.time p (0,a) + r, fderiv ℝ κ p (0,a)) := recover D hr (A (r,a))
  rw [hb] at h
  obtain ⟨ht,hk⟩ := Prod.mk.inj h
  obtain ⟨ha',hb'⟩ := tr a b hk.symm
  have hr' : r = 0 := by simpa [ha',hb'] using ht.symm
  exact Prod.ext hr' ha'

theorem shooting_of_transverse [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (C : TimeChart κ p) (D : TimeChart κ q) {τ : ℝ}
    (same : κ p = κ q) (elapsed : C.time p + τ = D.time q) (hne : τ ≠ 0)
    (hdim : Module.finrank ℝ E = 1 + Module.finrank ℝ V)
    (hs : ContDiffAt ℝ ∞ (fun z => (C.time z, κ z)) p)
    (hl : ContDiffAt ℝ ∞ D.lift (D.time q,κ q))
    (hr : ∀ᶠ y in 𝓝 (D.time q,κ q), (D.time (D.lift y), κ (D.lift y)) = y)
    (tr : ∀ a b : V, fderiv ℝ κ p (0,a) = fderiv ℝ κ q (0,b) → a = 0 ∧ b = 0) :
    Nonempty (Shooting C D τ) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  apply C.shooting D same elapsed hne
  · let x := (τ,p.2)
    let F := fun z : ℝ × V => (C.time (p.1,z.2) + z.1,κ (p.1,z.2))
    have h0 : F x = (D.time q,κ q) := Prod.ext elapsed same
    have hi : ContDiffAt ℝ ∞ (fun z : ℝ × V => (p.1,z.2)) x :=
      contDiffAt_const.prodMk contDiffAt_snd
    have h := hs.comp x hi
    have hF : ContDiffAt ℝ ∞ F x := (h.fst.add contDiffAt_fst).prodMk h.snd
    rw [← h0] at hl
    exact (hl.comp x hF).fst
  · have he : Module.finrank ℝ (ℝ × V) = Module.finrank ℝ E := by
      rw [Module.finrank_prod,Module.finrank_self,hdim]
    let L := (fderiv ℝ (C.endpoint D) (τ,p.2)).toLinearMap
    let e := L.linearEquivOfInjective (endpoint_injective C D same elapsed hr tr) he
    exact ⟨e.toContinuousLinearEquiv,rfl⟩

end
end OnePatch.Physical.Geometry.Contour.TimeChart
