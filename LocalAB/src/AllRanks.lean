import Covariant
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Weak solenoidal injectivity for positive tensor ranks under the
explicit transport, extension and local analytic hypotheses.
For its geometric interpretation take an orthonormal frame and volume
measure on the interior of the original manifold. -/
namespace OnePatch.AllRanks
open Boundary Projection Ray Reduction Polarization Covariant Set MeasureTheory
open RankTwo (Frame Geodesic Covers)
open scoped ContDiff
noncomputable section
variable {E Q ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j m : ℕ} {γ : Family E Q} {O : Set E} {g : Frame E}
    [Fintype ι] (e : Basis ι ℝ E)

def pair (A B : T E m) : ℝ :=
  ∑ i : Fin m → ι, A (e ∘ i) * B (e ∘ i)

theorem pos (A : T E m) : 0 ≤ pair e A A :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem definite (A : T E m) (h : pair e A A = 0) : A = 0 := by
  have h₀ : A.toMultilinearMap = 0 := by
    apply e.ext_multilinear
    intro i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => mul_self_nonneg _)).mp h i (Finset.mem_univ i))
  exact ContinuousMultilinearMap.ext fun y => DFunLike.congr_fun h₀ y

variable [FiniteDimensional ℝ E]

theorem continuous_square {f : E → T E m} (hf : Continuous f) :
    Continuous (fun x => pair e (f x) (f x)) := by
  letI := Projection.finite (E := E) m ℝ
  apply continuous_finset_sum
  intro i _
  let P : T E m →ₗ[ℝ] ℝ :=
    { toFun := fun A => A (e ∘ i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc := P.toContinuousLinearMap.continuous.comp hf
  exact hc.mul hc

variable [MeasurableSpace E] (μ : Measure O)

/-- Orthogonality against symmetrized derivatives of all smooth
symmetric fields vanishing at the boundary. -/
def Weak (γ : Family E Q) (g : Frame E) (f : E → T E (j+1)) : Prop :=
  ∀ a : E → T E j, (∀ x, Symmetric (a x)) → ContDiff ℝ ∞ a →
    (∀ x ∈ γ.bd, a x = 0) → (∫ x : O, pair e (f x.val) (ds g a x.val) ∂μ) = 0

variable [BorelSpace E] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem vanish {f : E → T E (j+1)} (hf : Continuous f)
    (hk : IsCompact (closure O)) (weak : Weak e μ γ g f)
    {a : E → T E j} (hs : ∀ x, Symmetric (a x)) (ha : ContDiff ℝ ∞ a)
    (hb : ∀ x ∈ γ.bd, a x = 0) (he : EqOn f (ds g a) O) :
    EqOn f 0 (closure O) := by
  let p : O → ℝ := fun x => pair e (f x.val) (f x.val)
  have hc : Continuous p := (continuous_square e hf).comp continuous_subtype_val
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (continuous_square e hf).continuousOn
  have hi : Integrable p μ :=
    (integrable_const C).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hC _ (subset_closure x.property))
  have hz : (∫ x : O, p x ∂μ) = 0 := by
    rw [← weak a hs ha hb]
    apply integral_congr_ae
    filter_upwards with x
    rw [← he x.property]
  have h₀ := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg
    (show 0 ≤ p from fun _ => pos e _) hi).mp hz) hc continuous_const
  have ho : EqOn f 0 O := fun x hx => definite e _ (congrFun h₀ ⟨x,hx⟩)
  exact ho.closure hf continuous_const

variable {G H V W : Type} [TopologicalSpace G] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [T2Space G] [PreconnectedSpace G]
  [NoncompactSpace G] [FiniteDimensional ℝ H] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {u : E × Vel E → ℝ}


theorem injective [Nontrivial E] (hn : 1 < Module.rank ℝ E)
    (f : E → T E (j+1)) (hf : Continuous f) (hk : IsCompact (closure O))
    (hg : Geodesic γ g) (cover : Covers γ O) (hs : ∀ x ∈ O, Symmetric (f x))
    (weak : Weak e μ γ g f)
    (hc : ∀ q, Continuous (fun t => eval f (γ.path q t)))
    (hp : Ray.Primitive γ (eval f) u) (hu : Continuous u)
    (hsm : ∀ v, ContDiff ℝ ∞ (fun x => u (x,v)))
    (ext : ∀ s : Sampler E j, (∀ x ∈ γ.bd, ∀ v, u (x,v) = 0) →
      Nonempty (Extension G H V W s u))
    (hz : ray γ (eval f) = 0) : EqOn f 0 (closure O) := by
  obtain ⟨a,hs',ha,hb,he⟩ := Covariant.potential hn f hg cover hs hc hp hu hsm ext hz
  exact vanish e μ hf hk weak hs' ha hb he

end
end OnePatch.AllRanks
