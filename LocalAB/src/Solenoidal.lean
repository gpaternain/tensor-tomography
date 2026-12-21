import RankTwo

/-! Closing the rank-two reduction by testing against the potential.
The basis is to be chosen orthonormal for the frame metric, and μ is
the volume measure on the interior O. No compactness of O is needed. -/
namespace OnePatch.RankTwo
open Boundary Projection Set MeasureTheory Filter Topology Ray Reduction
open scoped ContDiff
noncomputable section

variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Tensor E} {γ : Family E Q} {g : Frame E} {O : Set E}
    (e : Basis ι ℝ E)

theorem tensor_zero {A : Tensor E} (h : ∀ i j, pair A (e i) (e j) = 0) : A = 0 := by
  have h₀ : A.curryLeft.toLinearMap = 0 := by
    apply e.ext
    intro i
    change A.curryLeft (e i) = 0
    apply (continuousMultilinearCurryFin1 ℝ E ℝ).injective
    rw [map_zero]
    have h₁ : (continuousMultilinearCurryFin1 ℝ E ℝ (A.curryLeft (e i))).toLinearMap = 0 :=
      e.ext (h i)
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h₁ x
  apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (Nat.succ 1) => E) ℝ).injective
  change A.curryLeft = 0
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h₀ x

variable [Fintype ι] [MeasurableSpace E] (μ : Measure O)

def energy (f : E → Tensor E) (x : O) :=
  ∑ i, ∑ j, pair (f x.val) (e i) (e j) * pair (f x.val) (e i) (e j)

def Weak (γ : Family E Q) (g : Frame E) (f : E → Tensor E) : Prop :=
  ∀ a : E → Form E, ContDiff ℝ ∞ a → (∀ x ∈ γ.bd, a x = 0) →
    (∫ x : O, ∑ i, ∑ j, pair (f x.val) (e i) (e j) * sym g a x.val (e i) (e j) ∂μ) = 0

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] in
theorem energy_continuous (hf : Continuous f) : Continuous (energy (O := O) e f) := by
  letI := Projection.finite (E := E) 2 ℝ
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  let P : Tensor E →ₗ[ℝ] ℝ :=
    { toFun := fun A => pair A (e i) (e j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc := P.toContinuousLinearMap.continuous.comp (hf.comp (continuous_subtype_val (p := O)))
  exact hc.mul hc

variable [μ.IsOpenPosMeasure]

/-- From the potential conclusion to vanishing on the entire closure. -/
theorem vanish (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : Symmetric f) (weak : Weak e μ γ g f) (hi : Integrable (energy e f) μ)
    (h : Potential γ 1 (eval f)) :
    ∀ x ∈ closure O, f x = 0 := by
  obtain ⟨a,ha,hb,hd⟩ := diagonal hg cover h
  have he := polarize hs hd
  have hz : (∫ x : O, energy e f x ∂μ) = 0 := by
    rw [← weak a ha hb]
    apply integral_congr_ae
    filter_upwards with x
    simp only [energy, ← he x.val x.property]
  have hn : 0 ≤ energy (O := O) e f := by
    intro x
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have h₀ := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hn hi).mp hz)
    (energy_continuous e hf) continuous_const
  refine fun x hx => closure_minimal (t := {y | f y = 0}) ?_
    (isClosed_eq hf continuous_const) hx
  intro y hy
  apply tensor_zero e
  intro i j
  have h₁ := congrFun h₀ (⟨y,hy⟩ : O)
  simp only [energy,Pi.zero_apply] at h₁
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _)).mp h₁ i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => mul_self_nonneg _)).mp h₂ j (Finset.mem_univ j))

/-- The conditional solenoidal injectivity statement. No potential or
vanishing restriction on f is part of the chart hypotheses. -/
theorem injective {G H V W : Type} [TopologicalSpace G]
    [T2Space G] [PreconnectedSpace G] [NoncompactSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {u : E × Vel E → ℝ} (hn : 1 < Module.rank ℝ E)
    (hg : Geodesic γ g) (cover : Covers γ O) (hf : Continuous f)
    (hs : Symmetric f) (weak : Weak e μ γ g f) (hi : Integrable (energy e f) μ)
    (hc : ∀ q, Continuous (fun t => eval f (γ.path q t)))
    (hp : Ray.Primitive γ (eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E 1, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Extension G H V W s u))
    (hz : ray γ (eval f) = 0) :
    ∀ x ∈ closure O, f x = 0 :=
  vanish e μ hg cover hf hs weak hi (potential hn f hc hp hu hsm ext hz)

end
end OnePatch.RankTwo
