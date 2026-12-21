import ABMixed
import ABAnalytic
import ABSlopeGerm

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6500

variable {X Y D : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n m : ℕ} {p : X × (Fin n → ℝ)} {u v : X × (Fin n → ℝ) → ℝ}

/-- Pullback by a smooth change of base and finitely many mixed germs. -/
theorem Mixed.pull {w : Y × (Fin m → ℝ) → ℝ}
    {a : X → Y} {g : X × (Fin n → ℝ) → (Fin m → ℝ)}
    (hw : Mixed w (a p.1,g p))
    (ha : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ a x)
    (hg : ∀ i, Mixed (fun z => g z i) p) :
    Mixed (fun z => w (a z.1,g z)) p := by
  have ht' : Tendsto (fun z => (a z.1,g z)) (𝓝 p) (𝓝 (a p.1,g p)) :=
    (ha.self_of_nhds.continuousAt.comp continuousAt_fst).tendsto.prodMk_nhds
      ((contDiffAt_pi (Φ := g)).mpr fun i => (hg i).smooth.self_of_nhds).continuousAt.tendsto
  obtain ⟨W,hW,eW⟩ := hw
  unfold Mixed at hg
  choose G hG eG using hg
  let P := (p.1, realAngles p.2)
  let H : X × (Fin n → ℂ) → Y × (Fin m → ℂ) := fun z => (a z.1,fun i => G i z)
  let R : X × (Fin n → ℝ) → X × (Fin n → ℂ) := fun z => (z.1,realAngles z.2)
  have he : ∀ᶠ z in 𝓝 p, H (R z) = (a z.1,realAngles (g z)) := by
    filter_upwards [eventually_all.mpr eG] with z hz
    exact Prod.ext rfl (funext hz)
  have hs : ∀ᶠ z in 𝓝 P, ContDiffAt ℝ ∞ H z ∧
      DifferentiableAt ℂ (fun w => (H (z.1,w)).2) z.2 := by
    filter_upwards [eventually_all.mpr hG, (continuousAt_fst (p := P)).tendsto.eventually ha]
      with z hz hx
    exact ⟨(hx.comp z contDiffAt_fst).prodMk (contDiffAt_pi.mpr fun i => (hz i).1),
      differentiableAt_pi.mpr fun i => (hz i).2⟩
  have ht : Tendsto H (𝓝 P) (𝓝 (a p.1,realAngles (g p))) := by
    rw [← he.self_of_nhds]
    exact hs.self_of_nhds.1.continuousAt
  refine ⟨W ∘ H,?_,?_⟩
  · filter_upwards [hs,ht.eventually hW] with z hz hy
    exact ⟨hy.1.comp z hz.1,hy.2.comp (f := fun w => (H (z.1,w)).2) (g := fun w => W ((H z).1,w)) z.2 hz.2⟩
  · filter_upwards [he,ht'.eventually eW] with z hz hw
    change W (H (R z)) = _
    rw [hz,hw]

theorem MixedMap.linear {f : X × (Fin n → ℝ) → Y}
    (hf : MixedMap f p) (A : Y →L[ℝ] D) : MixedMap (fun z => A (f z)) p :=
  fun L => hf (L.comp A)

theorem MixedMap.of_analytic {f : (Fin n → ℝ) → Y} (h : AnalyticAt ℝ f p.2) :
    MixedMap (fun z => f z.2) p :=
  fun L => Mixed.of_analytic ((L.analyticAt _).comp h)

theorem MixedMap.analytic_comp [FiniteDimensional ℝ Y] {f : X × (Fin n → ℝ) → Y} {g : Y → ℝ}
    (hf : MixedMap f p) (h : AnalyticAt ℝ g (f p)) : Mixed (fun z => g (f z)) p := by
  let B : Y ≃L[ℝ] (Fin (Module.finrank ℝ Y) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h₀ : AnalyticAt ℝ g (B.symm (B (f p))) := by simpa
  have h₁ : Mixed (fun z => g (B.symm z.2)) (p.1,B (f p)) :=
    Mixed.of_analytic (f := fun y => g (B.symm y)) (p := (p.1,B (f p)))
      (h₀.comp (f := B.symm.toContinuousLinearMap) (B.symm.toContinuousLinearMap.analyticAt _))
  have h₂ := Mixed.pull (a := id) (p := p) (g := fun z => B (f z)) h₁
    (Eventually.of_forall fun _ => contDiffAt_id)
    (fun i => hf ((ContinuousLinearMap.proj i).comp B.toContinuousLinearMap))
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h₂

theorem MixedMap.post [FiniteDimensional ℝ Y] {f : X × (Fin n → ℝ) → Y} {g : Y → D}
    (hf : MixedMap f p) (h : AnalyticAt ℝ g (f p)) : MixedMap (fun z => g (f z)) p :=
  fun L => hf.analytic_comp ((L.analyticAt _).comp h)

theorem MixedMap.smul {f : X × (Fin n → ℝ) → Y}
    (hf : MixedMap f p) (hu : Mixed u p) : MixedMap (fun z => u z • f z) p := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact hu.mul (hf L)

theorem MixedMap.apply_smooth [FiniteDimensional ℝ Y]
    {f : X × (Fin n → ℝ) → Y} {A : X → Y →L[ℝ] D}
    (hf : MixedMap f p) (hA : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ A x) :
    MixedMap (fun z => A z.1 (f z)) p := by
  let e := Module.finBasis ℝ Y
  let ℓ := fun i => (e.coord i).toContinuousLinearMap
  have he (z : Y) : ∑ i, ℓ i z • e i = z := e.sum_repr z
  intro L
  have ha (i) : Mixed (fun z => L (A z.1 (e i))) p := by
    apply Mixed.base (b := fun x => L (A x (e i)))
    filter_upwards [hA] with x hx
    exact L.contDiff.contDiffAt.comp x (hx.clm_apply contDiffAt_const)
  apply (Mixed.sum Finset.univ (fun i => (hf (ℓ i)).mul (ha i))).congr
  filter_upwards with z
  simpa only [Function.comp_apply,map_sum,map_smul,smul_eq_mul] using congrArg (L ∘ A z.1) (he (f z))

end
end OnePatch.Physical.Geometry.Contour

