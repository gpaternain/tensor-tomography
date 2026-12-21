import LocalConclusion

namespace OnePatch.Physical.Geometry
open Laurent Laurent.Circle Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

variable {E V : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {T : ℝ} (ht : 0 < T) {rank : ℕ}
  {F : E → ℝ × V → ℂ} {P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {O U : Set (E × V)} {p : E} {d : Gaussian.Data ((E × V) →ᵇ ℂ) circleMeasure T}

/-- The germ and the contour are linked on the same open set of base
points and slopes. Uniformity of the germ's convergence is explicit. -/
structure Germ (ht : 0 < T) (rank : ℕ) (O : Set (E × V))
    (F : E → ℝ × V → ℂ) (P : E → FormalMultilinearSeries ℝ (ℝ × V) ℂ)
    (d : Gaussian.Data ((E × V) →ᵇ ℂ) circleMeasure T) : Prop where
  real : ∀ y, ∀ᶠ z in 𝓝 0, conj (F y z) = F y z
  series : ∀ y, HasFPowerSeriesAt (F y) (P y) 0
  radius : ∀ w ∈ O, T⁻¹ • ((1,w.2) : ℝ × V) ∈ EMetric.ball 0 (P w.1).radius
  identity : ∀ w ∈ O, ∀ η, d.K η w = integral T (boundary ht rank (P w.1) w.2) η
  outside : ∀ w ∉ O, ∀ η, ‖d.K (-η) w‖ = ‖d.K η w‖

theorem Germ.even (g : Germ ht rank O F P d) (η : ℝ) (w : E × V) :
    ‖d.K (-η) w‖ = ‖d.K η w‖ := by
  by_cases h : w ∈ O
  · have he := circle_reality (g.series w.1) ht rank (g.radius w h)
      Complex.conjLIE.toLinearIsometry (fun z x => map_mul conj z x) (g.real w.1) η
    rw [circleData_K,circleData_K] at he
    rw [g.identity w h,g.identity w h]
    exact he
  · exact g.outside w h η

theorem kill_terms {P : FormalMultilinearSeries ℝ (ℝ × V) ℂ} {b : V}
    (large : T⁻¹ • ((1,b) : ℝ × V) ∈ EMetric.ball 0 P.radius)
    (zero : ∀ η, integral T (boundary ht rank P b) η = 0) (n : ℕ) (hn : rank ≤ n) :
    term P n (1,b) = 0 := by
  exact (circle ht).negative_zero (expansion ht rank P b large)
    (Eventually.of_forall fun η => (transform_eq_integral ht _ η).trans (zero η)) n hn

theorem Germ.recover (g : Germ ht rank O F P d) (hU : IsOpen U)
    (hp : (p,0) ∈ U) (hu : U ⊆ O) (hz : ∀ η, ∀ x ∈ U, d.K η x = 0) :
    ∀ᶠ y in 𝓝 p, ∀ n ≥ rank, ∀ z, term (P y) n z = 0 := by
  obtain ⟨A,hA,B,hB,hs⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hp)
  filter_upwards [hA] with y hy
  intro n hn
  apply slice_zero
  filter_upwards [hB] with b hb
  have h : (y,b) ∈ U := hs ⟨hy,hb⟩
  exact kill_terms ht (P := P y) (b := b) (g.radius (y,b) (hu h))
    (fun η => (g.identity (y,b) (hu h) η).symm.trans (hz η _ h)) n hn

theorem common_cone (h : ∀ᶠ y in 𝓝 p, ∀ n ≥ rank, ∀ z, term (P y) n z = 0)
    (hs : ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), HasSum (fun n => term (P w.1) n w.2) (F w.1 w.2)) :
    ∀ᶠ w in 𝓝 (p,(0 : ℝ × V)), ∀ (l : ℝ) (z : ℝ × V), l ≠ 0 → l⁻¹ • z = w.2 →
      Laurent.extend rank (F w.1) l z =
        ∑ n ∈ Finset.range rank, l^(rank-1-n) • term (P w.1) n z := by
  filter_upwards [hs,(continuous_fst.tendsto (p,(0 : ℝ × V))).eventually h] with w he hy
  intro l z hl hw
  have hf : F w.1 w.2 = ∑ n ∈ Finset.range rank, term (P w.1) n w.2 :=
    he.unique (hasSum_sum_of_ne_finset_zero fun n hn =>
      hy n (le_of_not_gt fun h' => hn (Finset.mem_range.mpr h')) w.2)
  rw [Laurent.extend,hw,hf,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [← hw,term_smul,smul_smul]
  have hh := Finset.mem_range.mp hn
  have hi : ((rank - 1 - n : ℕ) : ℤ) = (rank : ℤ) - 1 - n := by omega
  rw [← zpow_natCast l (rank-1-n),hi,zpow_sub₀ hl ((rank : ℤ)-1) n,zpow_natCast,div_eq_mul_inv,inv_pow]

end
end OnePatch.Physical.Geometry

