import KPotential
import KFluxCov

/-! The pointwise divergence condition in the chosen orthonormal frame. -/
namespace OnePatch.Physical.Geometry.Contour

open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Metric Glancing RayBall
variable [FiniteDimensional ℝ E] {σ τ : E → E →L[ℝ] E} {k : ℕ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {U : Set E} {φ : ℝ × (E × E) → E × E}

open MeasureTheory
variable {ι : Type} [Fintype ι]

private theorem global_zero (e : OrthonormalBasis ι ℝ E)
    (hσ : ContDiff ℝ ∞ σ) (hinv : ∀ x, (σ x).IsInvertible)
    (hf : ContDiff ℝ ∞ f) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (sol : AllRanks.CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pot : FramePotential σ f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let g := leviFrame σ
  have hsigma : ContDiff ℝ ∞ g.σ := hσ
  have metric := leviFrame_metric σ
  have hd := frameDensity_smooth hsigma hinv
  have hp : ∀ x ∈ ball (0:E) 1, 0 < frameDensity g x :=
    fun x _ => frameDensity_pos hinv x
  have volume := frame_volume e hsigma hinv metric (leviFrame_torsion hinv)
  let μ := (Measure.addHaar : Measure E)
  letI := density_open μ isOpen_ball hd.continuous hp
  letI := density_finite μ isOpen_ball
    ((isCompact_closedBall (0:E) 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    hd.continuous hp
  have weak := AllRanks.weak_ball_covariant e μ hp hd hf hs hsigma
    (fun x _ => metric x) (fun x _ => volume x) sol
  exact pot.vanish e (densityMeasure μ (ball (0:E) 1) (frameDensity g)) hf.continuous weak

theorem FramePotential.solenoidal_zero (e : OrthonormalBasis ι ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hσ : ContDiffOn ℝ ∞ σ U) (hinv : ∀ x ∈ U, (σ x).IsInvertible)
    (hf : ContDiffOn ℝ ∞ f U) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (f x))
    (sol : AllRanks.CovariantSolenoidal e (leviFrame σ) f (ball (0:E) 1))
    (pot : FramePotential σ f) :
    ∀ x ∈ closedBall (0:E) 1, f x = 0 := by
  obtain ⟨r,hr,hU,heq⟩ := contract_ball ho hu
  have ht : ContDiff ℝ ∞ (σ ∘ r) := contDiff_iff_contDiffAt.mpr fun x =>
    (hσ.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  have hk : ContDiff ℝ ∞ (f ∘ r) := contDiff_iff_contDiffAt.mpr fun x =>
    (hf.contDiffAt (ho.mem_nhds (hU x))).comp x hr.contDiffAt
  have hτ (x : E) (hx : x ∈ closedBall (0:E) 1) : (σ ∘ r) =ᶠ[𝓝 x] σ :=
    (heq x hx).fun_comp σ
  have hff (x : E) (hx : x ∈ closedBall (0:E) 1) : (f ∘ r) =ᶠ[𝓝 x] f :=
    (heq x hx).fun_comp f
  have sym : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric ((f ∘ r) x) := by
    intro x hx
    rw [(hff x (ball_subset_closedBall hx)).eq_of_nhds]
    exact hs x hx
  have sol' : AllRanks.CovariantSolenoidal e (leviFrame (σ ∘ r)) (f ∘ r) (ball (0:E) 1) := by
    intro x hx j
    have h := hτ x (ball_subset_closedBall hx)
    have hf' := hff x (ball_subset_closedBall hx)
    have eq : Covariant.nabla (leviFrame (σ ∘ r)) (f ∘ r) x = Covariant.nabla (leviFrame σ) f x := by
      unfold Covariant.nabla
      rw [hf'.fderiv_eq,hf'.eq_of_nhds,(leviFrame_congr h).eq_of_nhds,
        show (leviFrame (σ ∘ r)).σ x = (leviFrame σ).σ x from h.eq_of_nhds]
    simp only [eq]
    exact sol x hx j
  obtain ⟨a,ha,hd,hb,he⟩ := pot
  have pot' : FramePotential (σ ∘ r) (f ∘ r) := by
    refine ⟨a,ha,hd,hb,?_⟩
    intro x hx
    have h := hτ x (ball_subset_closedBall hx)
    rw [(hff x (ball_subset_closedBall hx)).eq_of_nhds,he hx]
    unfold Covariant.ds Covariant.nabla
    rw [(leviFrame_congr h).eq_of_nhds,
      show (leviFrame (σ ∘ r)).σ x = (leviFrame σ).σ x from h.eq_of_nhds]
  have hz := global_zero e ht (fun x => hinv _ (hU x)) hk sym sol' pot'
  exact fun x hx => (hff x hx).eq_of_nhds.symm.trans (hz x hx)

variable {F : E → E [×(k+1)]→L[ℝ] ℝ} {A : E → E →L[ℝ] E →L[ℝ] ℝ}

/-- The trace in the derivative index and the first covariant index
vanishes in the interior. The sign convention does not affect its kernel. -/
def tensorSolenoidal (A : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E)
    (F : E → E [×(k+1)]→L[ℝ] ℝ) : Prop :=
  AllRanks.CovariantSolenoidal (stdOrthonormalBasis ℝ E) (leviFrame (metricFrame A U))
    (tensorInFrame (metricFrame A U) F) (ball (0:E) 1)

/-- Solenoidal injectivity on a simple ball in any dimension at least three,
for all positive tensor ranks. -/
theorem Iₘ_injective_of_dim_ge_three (dim : 3 ≤ Module.finrank ℝ E)
    (ho : IsOpen U) (hu : closedBall (0:E) 1 ⊆ U)
    (hA : SimpleMetric A U)
    (hf : ContDiffOn ℝ ∞ F U) (hs : ∀ x ∈ ball (0:E) 1, Polarization.Symmetric (F x))
    (sol : tensorSolenoidal A U F)
    (hz : ∀ z T, BoundaryChord A U z T → Iₘ A U F z T = 0) :
    ∀ x ∈ closedBall (0:E) 1, F x = 0 := by
  obtain ⟨ht,hi,_⟩ := metricFrame_spec hA.toSmoothMetric
  have pot : FramePotential (metricFrame A U) (tensorInFrame (metricFrame A U) F) :=
    Iₘ_potential_of_dim_ge_three dim ho hu hA hf hs hz
  have hv := pot.solenoidal_zero (stdOrthonormalBasis ℝ E) ho hu ht hi
    (tensorInFrame_smooth ht hf) (fun x hx => tensorInFrame_symmetric (hs x hx)) sol
  exact fun x hx => tensorInFrame_zero (hi _ (hu hx)) (hv x hx)

end
end OnePatch.Physical.Geometry.Contour
