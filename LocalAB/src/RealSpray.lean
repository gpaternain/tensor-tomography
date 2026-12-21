import CircleEquation
import ExteriorUnique
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! An identity on positive real slopes implies the spray identity on the
full complex circle, and the vertical derivative is constructed there. -/
namespace OnePatch.Physical.Geometry.Contour
open Laurent.Circle Frequency Set Filter Topology Metric
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U W : E → ℝ →ᵇ ℂ} {T : ℝ} {O : Set E}
    {H : E → ℂ → ℂ} {J : Type*} [Fintype J] {spray : J → Monomial E}

def exteriorTerm (a : Monomial E) (H : E → ℂ → ℂ) (x : E) (t : ℂ) :=
  match a with
  | .horizontal j v c _ => (c x : ℂ) * (t^j * fderiv ℝ (fun y => H y t) x v)
  | .vertical j c _ => (c x : ℂ) * (t^j * deriv (H x) t)
  | .source j c _ => c x * (t^j * H x t)

def RealSpray (spray : J → Monomial E) (O : Set E) (H : E → ℂ → ℂ) : Prop :=
  ∀ x ∈ O, ∃ (N : ℕ) (c : ℕ → ℂ), ∀ᶠ t : ℝ in atTop,
    ∑ i, exteriorTerm (spray i) H x t = ∑ n ∈ Finset.range N, (t:ℂ)^((N:ℤ)-1-n) * c n

def Exterior (H : E → ℂ → ℂ) (T : ℝ) (O : Set E) : Prop :=
  ∀ x ∈ O, ∀ z : ℂ, T ≤ ‖z‖ → AnalyticAt ℂ (H x) z ∧
    ∀ v : E, AnalyticAt ℂ (fun t => fderiv ℝ (fun y => H y t) x v) z

theorem exterior_analytic (ha : Exterior H T O) {x : E} (hx : x ∈ O) (a : Monomial E)
    (z : ℂ) (hz : T ≤ ‖z‖) : AnalyticAt ℂ (exteriorTerm a H x) z := by
  obtain ⟨h,d⟩ := ha x hx z hz
  have hid : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
  cases a with
  | horizontal j v c _ => exact analyticAt_const.fun_mul ((hid.fun_pow j).fun_mul (d v))
  | vertical j c _ => exact analyticAt_const.fun_mul ((hid.fun_pow j).fun_mul h.deriv)
  | source j c _ => exact analyticAt_const.fun_mul ((hid.fun_pow j).fun_mul h)

theorem RealSpray.extend (hs : RealSpray spray O H) (ha : Exterior H T O) {x : E}
    (hx : x ∈ O) : ∃ (N : ℕ) (c : ℕ → ℂ), ∀ z : ℂ, T ≤ ‖z‖ →
        ∑ i, exteriorTerm (spray i) H x z = ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n := by
  obtain ⟨N,c,hc⟩ := hs _ hx
  refine ⟨N,c,exterior_unique (T := T)
    (f := fun z => ∑ i, exteriorTerm (spray i) H x z)
    (g := fun z => ∑ n ∈ Finset.range N, z^((N:ℤ)-1-n) * c n) ?_ ?_ hc⟩
  · intro z hz
    exact Finset.univ.analyticAt_sum (f := fun i => exteriorTerm (spray i) H x)
      (fun i _ => exterior_analytic ha hx _ z hz)
  · intro z _
    refine (Finset.range N).analyticAt_sum
      (f := fun (n : ℕ) (z : ℂ) => z^((N:ℤ)-1-n) * c n) ?_
    intro n hn
    have hid : AnalyticAt ℂ (fun z : ℂ => z) z := analyticAt_id
    have h : (0:ℤ) ≤ (N:ℤ)-1-n := by
      have := Finset.mem_range.mp hn
      omega
    exact (hid.fun_zpow_nonneg h).fun_mul analyticAt_const

private theorem tangent (T θ : ℝ) :
    HasDerivAt (point T) (Complex.I * point T θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 θ := by
    simpa using (hasDerivAt_id' θ).ofReal_comp
  unfold point
  convert ((h.mul_const Complex.I).cexp.const_mul (T : ℂ)) using 1
  ring

theorem circle_vertical (ht : 0 < T) (ha : Exterior H T O) :
    ∃ W : E → ℝ →ᵇ ℂ, ∀ x ∈ O, ∀ θ, W x θ = deriv (H x) (point T θ) := by
  classical
  suffices ∀ x, ∃ w : ℝ →ᵇ ℂ, x ∈ O → ∀ θ, w θ = deriv (H x) (point T θ) by
    choose W hW using this
    exact ⟨W,hW⟩
  intro x
  by_cases hx : x ∈ O
  · have h : ∀ z ∈ sphere (0:ℂ) T, ContinuousAt (deriv (H x)) z := by
      intro z hz
      exact (ha _ hx z (le_of_eq (mem_sphere_zero_iff_norm.mp hz).symm)).1.deriv.continuousAt
    have hc : ContinuousOn (deriv (H x)) (sphere 0 T) :=
      fun z hz => (h z hz).continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_sphere (0:ℂ) T).exists_bound_of_continuousOn hc
    have hp : ∀ θ, point T θ ∈ sphere (0:ℂ) T :=
      fun θ => mem_sphere_zero_iff_norm.mpr (point_norm ht θ)
    have hcont : Continuous (fun θ => deriv (H x) (point T θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        (h _ (hp θ)).comp (tangent T θ).continuousAt
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hcont M (fun θ => hM _ (hp θ)),
      fun _ _ => rfl⟩
  · exact ⟨0,fun h => (hx h).elim⟩

theorem trace_differential (ho : IsOpen O) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ O, ∀ θ, U x θ = H x (point T θ)) {x : E} (hx : x ∈ O) (v : E) (θ : ℝ) :
    fderiv ℝ U x v θ = fderiv ℝ (fun y => H y (point T θ)) x v := by
  let L := (BoundedContinuousFunction.evalCLM (β := ℂ) ℂ θ).restrictScalars ℝ
  have h : L ∘ U =ᶠ[𝓝 x] fun y => H y (point T θ) :=
    (ho.eventually_mem hx).mono fun _ hy => he _ hy θ
  rw [← h.fderiv_eq, fderiv_comp x L.differentiableAt (hu.differentiable (by simp) x),
    L.fderiv]
  rfl

theorem from_real_spray (ht : 0 < T) (ho : IsOpen O) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ O, ∀ θ, U x θ = H x (point T θ))
    (ha : Exterior H T O) (hs : RealSpray spray O H) :
    ∃ W : E → ℝ →ᵇ ℂ, (∀ x ∈ O, ∀ θ, HasDerivAt (U x)
      (Complex.I * point T θ * W x θ) θ) ∧ Equation spray T O U W := by
  obtain ⟨W,hW⟩ := circle_vertical ht ha
  refine ⟨W,?_,?_⟩
  · intro x hx θ
    have hd := (ha x hx _ (point_norm ht θ).symm.le).1.differentiableAt.hasDerivAt
    rw [hW x hx θ,show ⇑(U x) = H x ∘ point T from funext (he x hx)]
    exact hd.scomp θ (tangent T θ)
  intro x hx
  obtain ⟨N,c,hc⟩ := hs.extend ha hx
  refine ⟨N,c,?_⟩
  intro θ
  rw [← hc _ (point_norm ht θ).symm.le]
  apply Finset.sum_congr rfl
  intro i _
  cases spray i <;> simp only [pointTerm,exteriorTerm,hW x hx,he x hx,trace_differential ho hu he hx]

end
end OnePatch.Physical.Geometry.Contour
