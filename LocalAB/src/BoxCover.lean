import Boxes
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Recenter in the real coordinate box. The finite cover is chosen on
one reference ball, so its cardinality bound depends only on the space.
No measurability or closedness of the allowed centres is needed. -/
namespace OnePatch.Physical.Geometry
open Set MeasureTheory Metric Boxes
noncomputable section

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem recenter_cover_uniform :
    ∃ n : ℕ, ∀ c : ℝ, 0 < c → ∀ P : Coord V → Prop,
      ∃ I : Finset (Coord V), I.card ≤ n ∧
      (∀ x ∈ I, x ∈ Q V (6*c) ∧ P x) ∧
      ∀ y ∈ Q V (6*c), P y → ∃ x ∈ I, y ∈ ball x (c/1000) := by
  classical
  obtain ⟨t,_,ht,hcover⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0:Coord V) 6) (by norm_num : (0:ℝ) < 1/2000)
  refine ⟨ht.toFinset.card, ?_⟩
  intro c hc P
  let F := fun y : Coord V => c⁻¹ • (y - centre V)
  let A := fun z : Coord V => ∃ x ∈ Q V (6*c), P x ∧ F x ∈ ball z (1/2000)
  let pick := fun z => if h : A z then Classical.choose h else (0:Coord V)
  have hp (z) (h : A z) : pick z ∈ Q V (6*c) ∧ P (pick z) ∧ F (pick z) ∈ ball z (1/2000) := by
    dsimp only [pick]
    rw [dif_pos h]
    exact Classical.choose_spec h
  let I := ht.toFinset.filter A
  refine ⟨I.image pick, Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_, ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    have h := hp z (Finset.mem_filter.mp hz).2
    exact ⟨h.1,h.2.1⟩
  · intro y hy hy'
    have hfy : F y ∈ closedBall (0:Coord V) 6 := by
      change dist y (centre V) < 6*c at hy
      rw [dist_eq_norm] at hy
      rw [mem_closedBall,dist_zero_right]
      unfold F
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hc.le,inv_mul_le_iff₀ hc,mul_comm c]
      exact hy.le
    obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcover hfy)
    have hz' : A z := ⟨y,hy,hy',hyz⟩
    have hm : z ∈ I := Finset.mem_filter.mpr ⟨ht.mem_toFinset.mpr hz,hz'⟩
    refine ⟨pick z,Finset.mem_image_of_mem _ hm,?_⟩
    have he : dist (F y) (F (pick z)) < 1/1000 := by
      have hd := mem_ball.mp (hp z hz').2.2
      rw [dist_comm] at hd
      exact (dist_triangle _ z _).trans_lt (by linarith only [hd,mem_ball.mp hyz])
    unfold F at he
    rw [dist_smul₀,dist_sub_right, norm_inv,Real.norm_of_nonneg hc.le, inv_mul_lt_iff₀ hc] at he
    rw [mem_ball]
    exact he.trans_eq (by ring)

theorem recenter_cover {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, ∀ P : Coord V → Prop,
      ∃ I : Finset (Coord V), I.card ≤ n ∧
      (∀ x ∈ I, x ∈ Q V (6*c) ∧ P x) ∧
      ∀ y ∈ Q V (6*c), P y → ∃ x ∈ I, y ∈ ball x (c/1000) := by
  obtain ⟨n,h⟩ := recenter_cover_uniform V
  exact ⟨n,h c hc⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem recenter_mass_uniform :
    ∃ n : ℕ, ∀ c : ℝ, 0 < c → ∀ (μ : Measure (Coord V)) (P : Coord V → Prop)
      (f : Coord V → ℝ) (K : ℝ), 0 ≤ K → IntegrableOn f (Q V (6*c)) μ →
      (∀ x ∈ Q V (6*c), 0 ≤ f x) → (∀ x ∈ Q V (6*c), ¬ P x → f x = 0) →
      (∀ x ∈ Q V (6*c), P x → (∫ y in Q V (6*c) ∩ ball x (c/1000), f y ∂μ) ≤ K) →
      (∫ y in Q V (6*c), f y ∂μ) ≤ n*K := by
  obtain ⟨n,hcover⟩ := recenter_cover_uniform V
  refine ⟨n,?_⟩
  intro c hc μ P f K hk hf hn hz hb
  obtain ⟨I,hi,hp,hc'⟩ := hcover c hc P
  let g := fun x : Coord V => (ball x (c/1000)).indicator f
  have hg (x) (_ : x ∈ I) : Integrable (g x) (μ.restrict (Q V (6*c))) :=
    Integrable.indicator hf measurableSet_ball
  have hle (y) (hy : y ∈ Q V (6*c)) : f y ≤ ∑ x ∈ I, g x y := by
    have hnon (x) (_ : x ∈ I) : 0 ≤ g x y := by
      by_cases h : y ∈ ball x (c/1000)
      · exact (hn y hy).trans_eq (indicator_of_mem h f).symm
      · exact le_of_eq (indicator_of_not_mem h f).symm
    by_cases h : P y
    · obtain ⟨x,hx,hxy⟩ := hc' y hy h
      exact (indicator_of_mem hxy f).symm.trans_le (Finset.single_le_sum hnon hx)
    · rw [hz y hy h]
      exact Finset.sum_nonneg hnon
  apply (setIntegral_mono_on hf (integrable_finset_sum I hg) measurableSet_ball hle).trans
  rw [integral_finset_sum I hg]
  have hs (x) (hx : x ∈ I) : (∫ y in Q V (6*c), g x y ∂μ) ≤ K := by
    unfold g
    rw [setIntegral_indicator measurableSet_ball]
    exact hb x (hp x hx).1 (hp x hx).2
  apply (Finset.sum_le_sum hs).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hk

theorem recenter_mass {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, ∀ (μ : Measure (Coord V)) (P : Coord V → Prop) (f : Coord V → ℝ) (K : ℝ),
      0 ≤ K → IntegrableOn f (Q V (6*c)) μ →
      (∀ x ∈ Q V (6*c), 0 ≤ f x) → (∀ x ∈ Q V (6*c), ¬ P x → f x = 0) →
      (∀ x ∈ Q V (6*c), P x → (∫ y in Q V (6*c) ∩ ball x (c/1000), f y ∂μ) ≤ K) →
      (∫ y in Q V (6*c), f y ∂μ) ≤ n*K := by
  obtain ⟨n,h⟩ := recenter_mass_uniform V
  exact ⟨n,h c hc⟩

end
end OnePatch.Physical.Geometry
