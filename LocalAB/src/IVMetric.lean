import IVGram

/-! Realize a smooth metric by a smooth orthonormal frame. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400


variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {A : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem gram_frame [FiniteDimensional ℝ E]
    (ha : ContDiffOn ℝ ∞ A U)
    (hs : ∀ x ∈ U, ∀ v w, A x v w = A x w v)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v) :
    ∃ σ : E → E →L[ℝ] E, ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, (σ x).IsInvertible) ∧
      ∀ x ∈ U, ∀ v w, A x (σ x v) (σ x w) = ⟪v,w⟫ := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨b,hb,ho,_⟩ := smooth_gram e ha hs hp Finset.univ
  let σ := fun x : E => ∑ i, (innerSL ℝ (e i)).smulRight (b i x)
  have hσ : ContDiffOn ℝ ∞ σ U :=
    ContDiffOn.sum fun i hi => contDiffOn_const.smulRight (hb i hi)
  have he (x : E) (v : E) : σ x v = ∑ i, ⟪e i,v⟫ • b i x := by
    simp [σ,ContinuousLinearMap.sum_apply]
  have hA (x : E) (hx : x ∈ U) (v w : E) : A x (σ x v) (σ x w) = ⟪v,w⟫ := by
    rw [he,he,← e.sum_inner_mul_inner v w]
    simp only [map_sum,map_smul,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hk (j) := ho x hx j (Finset.mem_univ j) i hi
    rw [real_inner_comm (e i) v,mul_comm]
    simp [hk]
  refine ⟨σ,hσ,?_,hA⟩
  intro x hx
  have hinj : Injective (σ x).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change σ x v = 0 at hv
    have h := hA x hx v v
    rw [hv,map_zero] at h
    exact inner_self_eq_zero.mp h.symm
  exact ⟨(LinearEquiv.ofBijective (σ x).toLinearMap
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩).toContinuousLinearEquiv,
    rfl⟩

/-- Specialization to the open coordinate domain of a three-manifold. -/
theorem metric_frame [FiniteDimensional ℝ E] (_dim : Module.finrank ℝ E = 3)
    (_ho : IsOpen U) (ha : ContDiffOn ℝ ∞ A U)
    (hs : ∀ x ∈ U, ∀ v w, A x v w = A x w v)
    (hp : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < A x v v) :
    ∃ σ : E → E →L[ℝ] E, ContDiffOn ℝ ∞ σ U ∧ (∀ x ∈ U, (σ x).IsInvertible) ∧
      ∀ x ∈ U, ∀ v w, A x (σ x v) (σ x w) = ⟪v,w⟫ :=
  gram_frame ha hs hp

end
end OnePatch.Physical.Geometry.Contour

