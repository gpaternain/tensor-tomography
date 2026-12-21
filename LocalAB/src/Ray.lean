import Projection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
Ray integrals and the smooth global reduction, in an orthonormal frame.
The concrete input to the transform is a field of homogeneous
polynomials of degree j+1. Potentials are characterized by the
derivative on each lifted chord. A symmetric tensor is represented
by its diagonal. This avoids any choice of symmetrization constants.
-/

namespace OnePatch.Ray
open Boundary Projection Geometry Filter Topology Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

/-- A family of lifted chords parametrized on closed time intervals.
The maps are defined for all real times but used only on the interval.
M is represented in a frame chart and ∂M is called bd. -/
structure Family (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  path : G → ℝ → E × Vel E
  len : G → ℝ
  pos : ∀ q, 0 < len q
  bd : Set E
  start : ∀ q, (path q 0).1 ∈ bd
  finish : ∀ q, (path q (len q)).1 ∈ bd
  ends : ∀ x ∈ bd, ∀ v, ∃ᶠ z in 𝓝 (x,v), ∃ q, z = path q 0 ∨ z = path q (len q)

variable (γ : Family E G)

def eval (a : E → E [×j]→L[ℝ] ℝ) (p : E × Vel E) := diag (a p.1) p.2.val

def ray (F : E × Vel E → ℝ) (q : G) :=
  ∫ t in (0:ℝ)..γ.len q, F (γ.path q t)

/-- Incoming primitive on each orbit. -/
def Primitive (F u : E × Vel E → ℝ) : Prop :=
  ∀ q t, t ∈ Icc 0 (γ.len q) →
    u (γ.path q t) = ∫ r in (0:ℝ)..t, F (γ.path q r)

def Derivative (a : E → E [×j]→L[ℝ] ℝ) (F : E × Vel E → ℝ) : Prop :=
  ∀ q t, t ∈ Ioo 0 (γ.len q) →
    HasDerivAt (fun r => eval a (γ.path q r)) (F (γ.path q t)) t

def Potential (j : ℕ) (F : E × Vel E → ℝ) : Prop :=
  ∃ a : E → E [×j]→L[ℝ] ℝ, ContDiff ℝ ∞ a ∧
    (∀ x ∈ γ.bd, a x = 0) ∧ Derivative γ a F

variable {γ : Family E G} {F u : E × Vel E → ℝ}

theorem boundary (hp : Primitive γ F u) (hu : Continuous u) (hz : ray γ F = 0) :
    ∀ x ∈ γ.bd, ∀ v, u (x,v) = 0 := by
  intro x hx v
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,⟨q,hq⟩,hne⟩ := ((γ.ends x hx v).and_eventually
    (hu.continuousAt.eventually_ne hn)).exists
  apply hne
  rcases hq with h | h
  · rw [h,hp q 0 (left_mem_Icc.mpr (γ.pos q).le),intervalIntegral.integral_same]
  · rw [h,hp q _ (right_mem_Icc.mpr (γ.pos q).le)]
    exact congrFun hz q

theorem derivative (hp : Primitive γ F u)
    (hc : ∀ q, Continuous (fun t => F (γ.path q t))) (q : G)
    {t : ℝ} (ht : t ∈ Ioo 0 (γ.len q)) :
    HasDerivAt (fun r => u (γ.path q r)) (F (γ.path q t)) t := by
  have hd := intervalIntegral.integral_hasDerivAt_right ((hc q).intervalIntegrable 0 t)
    ((hc q).stronglyMeasurableAtFilter volume (𝓝 t)) (hc q).continuousAt
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.eventually_mem ht] with r hr
  exact hp q r (Ioo_subset_Icc_self hr)

theorem ray_potential (ha : Potential γ j F)
    (hc : ∀ q, Continuous (fun t => F (γ.path q t)))
    (hc' : ∀ a : E → E [×j]→L[ℝ] ℝ, ContDiff ℝ ∞ a →
      ∀ q, ContinuousOn (fun t => eval a (γ.path q t)) (Icc 0 (γ.len q))) :
    ray γ F = 0 := by
  obtain ⟨a,hs,hb,hd⟩ := ha
  funext q
  unfold ray
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (γ.pos q).le
    (hc' a hs q) (hd q) ((hc q).intervalIntegrable _ _)]
  simp [eval,hb _ (γ.start q),hb _ (γ.finish q),diag]

def remainder (s : Sampler E j) (u : E × Vel E → ℝ) (p : E × Vel E) :=
  u p - s.proj (fun v => u (p.1,v)) p.2

def exceptional (w : E × Vel E → ℝ) (j : ℕ) :=
  {p | ¬Regular (Fibre.fields E E j) w p}

/-- Extension by zero gives a compact exceptional set as soon as
the extended primitive has compact support. -/
theorem compact (s : Sampler E j) {K : Set E} (hK : IsCompact K)
    [ProperSpace E] (h : ∀ x ∉ K, ∀ v, u (x,v) = 0) :
    IsCompact (exceptional (remainder s u) j) := by
  letI := compact_velocity (V := E)
  have closed : IsClosed (exceptional (remainder s u) j) := regular_open.isClosed_compl
  refine (hK.prod isCompact_univ).of_isClosed_subset closed ?_
  rintro ⟨x,v⟩ hirr
  refine ⟨?_,mem_univ _⟩
  by_contra hn
  apply hirr
  refine ⟨0,?_,?_⟩
  · intro y
    exact ⟨0,fun z => rfl⟩
  · filter_upwards [continuousAt_fst.tendsto.eventually
      (hK.isClosed.isOpen_compl.eventually_mem hn)] with p hp
    change u (p.1,p.2) - traceMap E j (s.lift (fun i => u (p.1,i.val))) p.2 = 0
    rw [h p.1 hp,show (fun i : s.points => u (p.1,i.val)) = 0 from funext (fun i => h p.1 hp i.val),
      map_zero,map_zero, Pi.zero_apply, sub_zero]

end
end OnePatch.Ray

