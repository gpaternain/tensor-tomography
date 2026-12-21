import ABDefs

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

/-- Testing by linear functionals avoids choosing complex norms on the
real target spaces. Only finite dimensional inputs will be composed. -/
def MixedMap (f : X × (Fin n → ℝ) → Y) (p : X × (Fin n → ℝ)) : Prop :=
  ∀ L : Y →L[ℝ] ℝ, Mixed (fun z => L (f z)) p

theorem mixed_real_cont : Continuous (@realAngles n) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem Mixed.congr (h : Mixed u p) (he : u =ᶠ[𝓝 p] v) : Mixed v p := by
  obtain ⟨W,hW,hR⟩ := h
  refine ⟨W,hW,?_⟩
  filter_upwards [hR,he] with z hz eq
  rw [hz,eq]

theorem Mixed.base {b : X → ℝ} (h : ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ b x) :
    Mixed (fun z => b z.1) p := by
  refine ⟨fun z => (b z.1 : ℂ),?_,Eventually.of_forall fun _ => rfl⟩
  filter_upwards [(continuousAt_fst (p := (p.1,realAngles p.2))).tendsto.eventually h] with z hz
  exact ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp z (hz.comp z contDiffAt_fst),
    differentiableAt_const _⟩

theorem Mixed.const (c : ℝ) : Mixed (fun _ => c) p :=
  Mixed.base (b := fun _ => c) (Eventually.of_forall fun _ => contDiffAt_const)

theorem Mixed.mul (hu : Mixed u p) (hv : Mixed v p) :
    Mixed (fun z => u z * v z) p := by
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨V,hV,eV⟩ := hv
  refine ⟨fun z => U z * V z,?_,?_⟩
  · filter_upwards [hU,hV] with z hz hy
    exact ⟨hz.1.mul hy.1,hz.2.mul hy.2⟩
  · filter_upwards [eU,eV] with z hz hy
    rw [hz,hy,Complex.ofReal_mul]

theorem Mixed.add (hu : Mixed u p) (hv : Mixed v p) :
    Mixed (fun z => u z + v z) p := by
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨V,hV,eV⟩ := hv
  refine ⟨fun z => U z + V z,?_,?_⟩
  · filter_upwards [hU,hV] with z hz hy
    exact ⟨hz.1.add hy.1,hz.2.add hy.2⟩
  · filter_upwards [eU,eV] with z hz hy
    rw [hz,hy,Complex.ofReal_add]

theorem Mixed.sub (hu : Mixed u p) (hv : Mixed v p) :
    Mixed (fun z => u z - v z) p := by
  obtain ⟨U,hU,eU⟩ := hu
  obtain ⟨V,hV,eV⟩ := hv
  refine ⟨fun z => U z - V z,?_,?_⟩
  · filter_upwards [hU,hV] with z hz hy
    exact ⟨hz.1.sub hy.1,hz.2.sub hy.2⟩
  · filter_upwards [eU,eV] with z hz hy
    rw [hz,hy,Complex.ofReal_sub]

theorem Mixed.pow (hu : Mixed u p) (k : ℕ) : Mixed (fun z => u z ^ k) p := by
  induction k with
  | zero => simpa only [pow_zero] using (Mixed.const (p := p) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hu

theorem Mixed.inv (hu : Mixed u p) (h : u p ≠ 0) : Mixed (fun z => (u z)⁻¹) p := by
  obtain ⟨U,hU,eU⟩ := hu
  have hn : U (p.1,realAngles p.2) ≠ 0 := by
    rw [eU.self_of_nhds]
    exact_mod_cast h
  refine ⟨fun z => (U z)⁻¹,?_,?_⟩
  · filter_upwards [hU,hU.self_of_nhds.1.continuousAt.eventually_ne hn] with z hz hy
    exact ⟨hz.1.inv hy,hz.2.inv hy⟩
  · filter_upwards [eU] with z hz
    rw [hz,Complex.ofReal_inv]

theorem Mixed.sum {ι : Type} (s : Finset ι) {f : ι → X × (Fin n → ℝ) → ℝ}
    (hf : ∀ i, Mixed (f i) p) : Mixed (fun z => ∑ i ∈ s, f i z) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Mixed.const (p := p) 0)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

end
end OnePatch.Physical.Geometry.Contour

