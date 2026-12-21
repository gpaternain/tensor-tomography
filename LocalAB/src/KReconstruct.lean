import KChart

/-! Returning from a finite Laurent expansion to a regular germ on the
unit sphere bundle. Homogenization gives a tensor at each base point.
Finite interpolation then obtains a smooth representative without any
regularity hypothesis on the coefficients of the expansion. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6500

variable {E V Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {c : VelocityChart E V} {p : E × V} {s : E → ℝ}
    {σ : E → E →L[ℝ] E} {C : ContactChart Z c.ev p s}

/-- Pad a homogeneous polynomial in the slopes by first-coordinate factors. -/
private theorem pad_term {k n : ℕ} (hn : n ≤ k) (A : (ℝ × Z) [×n]→L[ℝ] ℂ) :
    ∃ T : Velocity Z [×k]→L[ℝ] ℝ, ∀ v : Velocity Z,
      diag T v = v.1^(k-n) * (A (fun _ => v.2)).re := by
  induction k, hn using Nat.le_induction with
  | base =>
    let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × Z)
    refine ⟨Complex.reCLM.compContinuousMultilinearMap
      (A.compContinuousLinearMap (fun _ => L)),?_⟩
    intro v
    rw [Nat.sub_self,pow_zero,one_mul]
    rfl
  | succ k h ih =>
    obtain ⟨T,hT⟩ := ih
    let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × Z)
    refine ⟨ContinuousLinearMap.uncurryLeft (L.smulRight T),?_⟩
    intro v
    change v.1 * diag T v = _
    rw [hT,show k+1-n = k-n+1 by omega,pow_succ',mul_assoc]

/-- The expansion at one base point has a real rank-k representative
on the full coordinate velocity space. -/
theorem homogeneous_terms (k : ℕ) (P : FormalMultilinearSeries ℝ (ℝ × Z) ℂ) :
    ∃ T : Velocity Z [×k]→L[ℝ] ℝ, ∀ v : Velocity Z,
      diag T v = (∑ n ∈ Finset.range (k+1), v.1^(k-n) • Laurent.term P n v.2).re := by
  have hex (n : ℕ) : ∃ T : Velocity Z [×k]→L[ℝ] ℝ, n ≤ k →
      ∀ v : Velocity Z, diag T v = v.1^(k-n) * (Laurent.term P n v.2).re := by
    by_cases hn : n ≤ k
    · obtain ⟨T,hT⟩ := pad_term hn (P n)
      exact ⟨T,fun _ => hT⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose T hT using hex
  refine ⟨∑ n ∈ Finset.range (k+1), T n,?_⟩
  intro v
  rw [diag,ContinuousMultilinearMap.sum_apply,Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro n hn
  rw [Complex.smul_re,smul_eq_mul]
  exact hT n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) v

variable [FiniteDimensional ℝ E] {w : E × V → ℝ}

/-- On an open patch of velocities a pointwise tensor representative
has a smooth replacement as soon as the samples are smooth in the base. -/
theorem VelocityChart.regular_of_tensor_germ (c : VelocityChart E V) (k : ℕ)
    (hs : ∀ᶠ v in 𝓝 p.2, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => w (y,v)) x)
    (a : E → E [×k]→L[ℝ] ℝ)
    (he : ∀ᶠ z in 𝓝 p, w z = diag (a z.1) (c.θ z.2).val) :
    Regular (c.tensorFields k) w p := by
  classical
  obtain ⟨x,v⟩ := p
  rw [nhds_prod_eq,eventually_prod_iff] at he
  obtain ⟨b,hb,d,hd,h⟩ := he
  let A := {u | d u ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun r => w (r,u)) y}
  have hA : A ∈ 𝓝 v := hd.and hs
  letI := Projection.finite (E := E) k ℝ
  let S := Projection.traceMap E k
  obtain ⟨U,hU⟩ := (LinearMap.ker S).exists_isCompl
  let ev : V → U →ₗ[ℝ] ℝ := fun u =>
    (LinearMap.proj (c.θ u) : (Vel E → ℝ) →ₗ[ℝ] ℝ).comp (S.comp U.subtype)
  have sep (T : U) (hz : ∀ u ∈ A, ev u T = 0) : T = 0 := by
    have heq : ∀ᶠ z in 𝓝 (c.θ v), diag T.val z.val = diag (0 : E [×k]→L[ℝ] ℝ) z.val := by
      rw [← c.chart.map_nhds_eq,eventually_map]
      filter_upwards [hA] with u hu
      exact hz u hu
    have hc := Fibre.determine T.val 0 _ heq
    have hker : T.val ∈ LinearMap.ker S :=
      LinearMap.mem_ker.mpr (funext fun z => congrFun hc z.val)
    exact Subtype.ext (show T.val = 0 from
      (hU.disjoint.le_bot (show T.val ∈ (LinearMap.ker S) ⊓ U from ⟨hker,T.property⟩)))
  obtain ⟨I,L,hL⟩ := finite_markers (E := ev) (A := A) sep
  let samples (y : E) (i : I) := w (y,i.val.val)
  have hd' : ∀ᶠ y in 𝓝 x, ∀ i : I, ContDiffAt ℝ ∞ (fun r => samples r i) y :=
    eventually_all.mpr fun i => i.val.property.2
  have hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (U.subtypeL ∘ L ∘ samples) y := by
    filter_upwards [hd'] with y hy
    exact U.subtypeL.contDiff.contDiffAt.comp y
      (L.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr hy))
  obtain ⟨g,hg,hg'⟩ := smooth_germ hh
  refine ⟨_,⟨g,hg,rfl⟩,?_⟩
  rw [EventuallyEq,nhds_prod_eq,eventually_prod_iff]
  refine ⟨_,hb.and hg',d,hd,?_⟩
  intro y hy u hu
  have ha : a y ∈ (LinearMap.ker S) ⊔ U := by rw [hU.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨B,hB,D,hD,eq⟩ := Submodule.mem_sup.mp ha
  have hval : S (a y) = S D := by rw [← eq,map_add,LinearMap.mem_ker.mp hB,zero_add]
  let T : U := ⟨D,hD⟩
  have ht (r : V) (hr : d r) : w (y,r) = ev r T :=
    (h hy.1 hr).trans (congrFun hval (c.θ r))
  have hdata : samples y = fun i : I => ev i.val.val T := funext fun i => ht _ i.val.property.1
  have heq : g y = D := by
    rw [← show (U.subtypeL ∘ L ∘ samples) y = g y from hy.2,comp_apply,comp_apply,hdata,hL]
    rfl
  change w (y,u) = diag (g y) _
  rw [heq]
  exact ht _ hu

/-- A finite Laurent expansion on the normalized slopes. -/
def ContactChart.TensorExpansion (C : ContactChart Z c.ev p s) (k : ℕ)
    (u : E × V → ℝ) (P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ) : Prop :=
  ∀ᶠ x in 𝓝 ((0 : Space Z),(0 : ℝ × Z)), ∀ (y : ℝ) (z : ℝ × Z),
    y ≠ 0 → y⁻¹ • z = x.2 →
    Laurent.extend (k+1) (C.weighted k u x.1) y z =
      ∑ n ∈ Finset.range (k+1), y^(k-n) • Laurent.term (P x.1) n z

/-- Homogenize the transverse expansion of a difference and add back
the subtracted tensor. Smoothness is required only of the original germ
sampled at fixed velocities. -/
theorem ContactChart.Adapted.regular_of_difference_expansion
    (h : ContactChart.Adapted c p s σ C) (k : ℕ)
    (hs : ∀ᶠ v in 𝓝 p.2, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => w (y,v)) x)
    (a : E → E [×k]→L[ℝ] ℝ) {P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ}
    (H : C.TensorExpansion k (fun z => w z - diag (a z.1) (c.θ z.2).val) P) :
    Regular (c.tensorFields k) w p := by
  let u := fun z : E × V => w z - diag (a z.1) (c.θ z.2).val
  choose T hT using fun x => homogeneous_terms k (P (C.χ x))
  let B := fun x : E => (T x).compContinuousLinearMap
    (fun _ => ContactChart.frameMap C.χ σ x)
  apply c.regular_of_tensor_germ k hs (fun x => a x + B x)
  filter_upwards [C.inverse,C.weighted_inverse k u,C.direction.eventually H] with z hi hw he
  have hn : (C.v z).1 ≠ 0 := left_ne_zero_of_mul_eq_one hi.2.2
  have hu : (u z : ℂ) =
      Laurent.extend (k+1) (C.weighted k u (C.χ z.1)) (C.v z).1 (C.v z).2 := by
    simpa only [Laurent.extend,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,zpow_natCast,
      Complex.real_smul,Complex.ofReal_pow] using hw.symm
  have hb : u z = diag (B z.1) (c.θ z.2).val := by
    change u z = diag (T z.1) (ContactChart.frameMap C.χ σ z.1 (c.θ z.2).val)
    rw [← h.frame z,hT]
    exact congrArg Complex.re (hu.trans (he (C.v z).1 (C.v z).2 hn rfl))
  change w z = diag (a z.1) (c.θ z.2).val + diag (B z.1) (c.θ z.2).val
  exact sub_eq_iff_eq_add'.mp hb

theorem ContactChart.Adapted.regular_of_tensor_expansion
    (h : ContactChart.Adapted c p s σ C) (k : ℕ)
    (hs : ∀ᶠ v in 𝓝 p.2, ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ ∞ (fun y => w (y,v)) x)
    {P : Space Z → FormalMultilinearSeries ℝ (ℝ × Z) ℂ}
    (H : C.TensorExpansion k w P) :
    Regular (c.tensorFields k) w p := by
  refine h.regular_of_difference_expansion k hs 0 (P := P) ?_
  simpa [diag] using H

end
end OnePatch.Physical.Geometry.Contour
