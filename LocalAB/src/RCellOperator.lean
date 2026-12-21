import TraceCell

/-! Evaluation of the concrete spray on the germ of the unbuffered
contour. The radial powers act on r times the field in the q terms. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}


def cellD (h : ℝ) (v : Phase V) (f : Phase V → ℂ) (x : Phase V) :=
  (-Complex.I * (h:ℂ)) * partialD v f x

def cellOperator (s : Form (Phase V) ι) (h : ℝ) (f : Phase V → ℂ) (x : Phase V) : ℂ :=
  cellD h s.S f x + (-1:ℂ) * ((cellD h s.T)^[1] (cellD h s.Y f) x) +
    (∑ i, (s.b i).val x * cellD h (s.Z i) f x) +
    (∑ j, (s.q j).val x * ((cellD h s.T)^[j.val] (s.r.val * f) x)) +
    (∑ p, (s.g p).val x * ((cellD h s.T)^[p.2.val] (cellD h (s.U p.1) f) x)) +
    (∑ j, (s.c j).val x * ((cellD h s.T)^[j.val] f x))

variable {s : Form (Phase V) ι} {f g : Phase V → ℂ} {x : Phase V}

theorem cellD_congr (h : ℝ) (v : Phase V) (he : f =ᶠ[𝓝 x] g) :
    cellD h v f =ᶠ[𝓝 x] cellD h v g := by
  filter_upwards [eventually_eventually_nhds.mpr he] with y hy
  have hy' : f =ᶠ[𝓝 y] g := hy
  rw [cellD,cellD,partialD,partialD,hy'.fderiv_eq]

theorem cellD_iter_congr (h : ℝ) (v : Phase V) (m : ℕ) (he : f =ᶠ[𝓝 x] g) :
    (cellD h v)^[m] f =ᶠ[𝓝 x] (cellD h v)^[m] g := by
  induction m with
  | zero => exact he
  | succ m ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact cellD_congr h v ih

theorem cellOperator_congr (he : f =ᶠ[𝓝 x] g) :
    cellOperator s h f x = cellOperator s h g x := by
  have e (v : Phase V) := (cellD_congr h v he).eq_of_nhds
  have d (m : ℕ) (v : Phase V) :=
    (cellD_iter_congr h s.T m (cellD_congr h v he)).eq_of_nhds
  have r (m : ℕ) : (cellD h s.T)^[m] (s.r.val * f) x = (cellD h s.T)^[m] (s.r.val * g) x := (cellD_iter_congr h s.T m
    (Filter.EventuallyEq.mul (Filter.EventuallyEq.refl (𝓝 x) s.r.val) he)).eq_of_nhds
  have c (m : ℕ) := (cellD_iter_congr h s.T m he).eq_of_nhds
  simp only [cellOperator,d,r,c,e]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure (Phase V)} [μ.IsAddHaarMeasure] {Λ : Set (Phase V)}
    {k : Test μ Λ}

theorem cellD_test (h : ℝ) (v : Phase V) (k : Test μ Λ) :
    (Cutoff.D (coord μ Λ v) h k).val = cellD h v k.val := rfl

theorem cellD_iter_test (h : ℝ) (v : Phase V) (m : ℕ) (k : Test μ Λ) :
    ((Cutoff.D (coord μ Λ v) h ^ m) k).val = (cellD h v)^[m] k.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,cellD_test,ih,Function.iterate_succ_apply']

theorem cellOperator_eq (he : k.val =ᶠ[𝓝 x] f) :
    ((spray s μ Λ).operator h k).val x = cellOperator s h f x := by
  rw [← cellOperator_congr he]
  let ev := (LinearMap.proj x : (Phase V → ℂ) →ₗ[ℂ] ℂ).comp (tests μ Λ).subtype
  have ev_mul (a : Coef (Phase V)) (u : Test μ Λ) :
      ev (mult μ Λ a u) = a.val x * u.val x := rfl
  have ev_D (v : Phase V) (u : Test μ Λ) :
      ev (Cutoff.D (coord μ Λ v) h u) = cellD h v u.val x := rfl
  have ev_pow (v : Phase V) (m : ℕ) (u : Test μ Λ) :
      ev ((Cutoff.D (coord μ Λ v) h ^ m) u) = (cellD h v)^[m] u.val x :=
    congrFun (cellD_iter_test h v m u) x
  have mul_coe (a : Coef (Phase V)) (u : Test μ Λ) :
      (mult μ Λ a u).val = a.val * u.val := rfl
  change ev ((spray s μ Λ).operator h k) = _
  simp only [Cutoff.Spray.operator,spray,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.sum_apply,Module.End.mul_apply,map_add,map_sum,map_smul,ev_mul,ev_D,ev_pow,
    cellD_iter_test,cellD_test,cellOperator,mul_coe,smul_eq_mul]

end
end OnePatch.Physical.Geometry.Contour
