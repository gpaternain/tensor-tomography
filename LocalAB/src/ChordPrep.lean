import Chords
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Incoming time and chord coordinates. These are local data: neither
the charts nor the exponential map have to be invertible globally.
All differential identities are obtained by differentiating germs. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology OnePatch.Elimination
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000


variable {A B E V H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem differential_of_inverse {p : A} {F : A → B} {G : B → A}
    (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G (F p))
    (h : ∀ᶠ x in 𝓝 p, G (F x) = x) (v : A) :
    fderiv ℝ G (F p) (fderiv ℝ F p v) = v := by
  have he : G ∘ F =ᶠ[𝓝 p] id := h
  have d := (hg.hasFDerivAt.comp p hf.hasFDerivAt).unique
    ((hasFDerivAt_id p).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun d v

theorem injective_differential {p : A} {F : A → B} {G : B → A}
    (hf : DifferentiableAt ℝ F p) (hg : DifferentiableAt ℝ G (F p))
    (h : ∀ᶠ x in 𝓝 p, G (F x) = x) : Function.Injective (fderiv ℝ F p) :=
  Function.LeftInverse.injective (differential_of_inverse hf hg h)

/-- Incoming time together with the local coordinates of the incoming
point. The lift runs the geodesic to the specified time. -/
structure TimeChart (κ : E × V → H) (p : E × V) where
  time : E × V → ℝ
  lift : ℝ × H → E × V
  clock : DifferentiableAt ℝ time p
  coord : DifferentiableAt ℝ κ p
  smooth : DifferentiableAt ℝ lift (time p,κ p)
  left : ∀ᶠ x in 𝓝 p, lift (time x,κ x) = x
  right : ∀ᶠ y in 𝓝 (time p,κ p), κ (lift y) = y.2

variable {κ : E × V → H} {p q : E × V} {τ : ℝ}

namespace TimeChart
variable (C : TimeChart κ p)

def X : E × V := fderiv ℝ C.lift (C.time p,κ p) (1,0)

theorem base : C.lift (C.time p,κ p) = p := C.left.self_of_nhds

theorem kernel (x : E × V) (hx : fderiv ℝ κ p x = 0) : ∃ c : ℝ, x = c • C.X := by
  have h := differential_of_inverse (C.clock.prodMk C.coord) C.smooth C.left x
  rw [(C.clock.hasFDerivAt.prodMk C.coord.hasFDerivAt).fderiv] at h
  refine ⟨fderiv ℝ C.time p x,?_⟩
  unfold X
  rw [← map_smul]
  simpa only [ContinuousLinearMap.prod_apply,hx,Prod.smul_mk,smul_eq_mul,mul_one,smul_zero]
    using h.symm

include C in
theorem sub : Function.Surjective (fderiv ℝ κ p) := by
  have hd : HasFDerivAt κ (fderiv ℝ κ p) (C.lift (C.time p,κ p)) := by
    rw [C.base]
    exact C.coord.hasFDerivAt
  have he : κ ∘ C.lift =ᶠ[𝓝 (C.time p,κ p)] Prod.snd := C.right
  have h := (hd.comp _ C.smooth.hasFDerivAt).unique
    (hasFDerivAt_snd.congr_of_eventuallyEq he)
  exact fun y => ⟨fderiv ℝ C.lift (C.time p,κ p) (0,y),DFunLike.congr_fun h (0,y)⟩

end TimeChart

/-- Nonlinear data at one pair of times. The speed is evaluated at the
fixed initial base point, and `read` is the angular coordinate map.
The only simplicity input is a differentiable local logarithm at the
travel vector. -/
structure Shooting (C : TimeChart κ p) (D : TimeChart κ q) (τ : ℝ) where
  vel : V → E
  read : E → V
  speed : E → ℝ
  exp : E → E
  log : E → E
  same : κ p = κ q
  elapsed : C.time p + τ = D.time q
  dv : DifferentiableAt ℝ vel p.2
  dr : DifferentiableAt ℝ read (vel p.2)
  ds : DifferentiableAt ℝ speed (vel p.2)
  de : DifferentiableAt ℝ exp (τ • vel p.2)
  dl : DifferentiableAt ℝ log (exp (τ • vel p.2))
  angles : ∀ᶠ v in 𝓝 p.2, read (vel v) = v
  unit : ∀ᶠ v in 𝓝 p.2, speed (vel v) = 1
  positive : ∀ᶠ r : ℝ in 𝓝 1, speed (r • vel p.2) = r
  simple : ∀ᶠ w in 𝓝 (τ • vel p.2), log (exp w) = w
  shoot : ∀ᶠ z : ℝ × V in 𝓝 (τ,p.2),
    exp (z.1 • vel z.2) = (D.lift (C.time (p.1,z.2) + z.1, κ (p.1,z.2))).1

namespace Shooting
variable {C : TimeChart κ p} {D : TimeChart κ q} (S : Shooting C D τ)

def shift (_S : Shooting C D τ) (x : E × V) := (C.time x + τ,κ x)
def flow := D.lift ∘ S.shift

theorem shift_base : S.shift p = (D.time q,κ q) :=
  Prod.ext S.elapsed S.same

theorem shift_diff : DifferentiableAt ℝ S.shift p :=
  (C.clock.add_const _).prodMk C.coord

theorem flow_base : S.flow p = q := by
  rw [flow,Function.comp_apply,S.shift_base,D.base]

theorem flow_diff : DifferentiableAt ℝ S.flow p :=
  DifferentiableAt.comp p (by rw [S.shift_base]; exact D.smooth) S.shift_diff

theorem invariant (x : E × V) :
    fderiv ℝ κ q (fderiv ℝ S.flow p x) = fderiv ℝ κ p x := by
  have hd : HasFDerivAt κ (fderiv ℝ κ q) (S.flow p) := by
    rw [S.flow_base]
    exact D.coord.hasFDerivAt
  have he : κ ∘ S.flow =ᶠ[𝓝 p] κ := by
    have ht := S.shift_diff.continuousAt.tendsto
    rw [S.shift_base] at ht
    exact ht.eventually D.right
  have h := (hd.comp p S.flow_diff.hasFDerivAt).unique
    (C.coord.hasFDerivAt.congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h x

theorem normal (v : V) :
    fderiv ℝ S.speed (S.vel p.2) (fderiv ℝ S.vel p.2 v) = 0 := by
  have he : S.speed ∘ S.vel =ᶠ[𝓝 p.2] fun _ => (1 : ℝ) := S.unit
  have h := (S.ds.hasFDerivAt.comp _ S.dv.hasFDerivAt).unique
    ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
  exact DFunLike.congr_fun h v

theorem radial_speed : fderiv ℝ S.speed (S.vel p.2) (S.vel p.2) = 1 := by
  have hd : HasDerivAt (fun r : ℝ => r • S.vel p.2) (S.vel p.2) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (S.vel p.2)
  exact (S.ds.hasFDerivAt.comp_hasDerivAt_of_eq 1 hd (one_smul ℝ _).symm).unique
    ((hasDerivAt_id' _).congr_of_eventuallyEq S.positive)

theorem radial : fderiv ℝ S.exp (τ • S.vel p.2) (S.vel p.2) = D.X.1 := by
  have h : HasDerivAt (fun r : ℝ => r • S.vel p.2) (S.vel p.2) τ := by
    simpa using (hasDerivAt_id' τ).smul_const (S.vel p.2)
  have d : HasDerivAt (fun r : ℝ => (C.time p + r,κ p)) (1,0) τ :=
    ((hasDerivAt_id' _).const_add _).prodMk (hasDerivAt_const _ _)
  have d' : HasDerivAt (fun r => (D.lift (C.time p + r,κ p)).1) D.X.1 τ :=
    (D.smooth.hasFDerivAt.comp_hasDerivAt_of_eq τ d S.shift_base.symm).fst
  have ht : Tendsto (fun r : ℝ => (r,p.2)) (𝓝 τ) (𝓝 (τ,p.2)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (S.de.hasFDerivAt.comp_hasDerivAt _ h).unique
    (d'.congr_of_eventuallyEq (ht.eventually S.shoot))

theorem vertical (v : V) : (fderiv ℝ S.flow p (0,v)).1 =
    fderiv ℝ S.exp (τ • S.vel p.2) (τ • fderiv ℝ S.vel p.2 v) := by
  have hi : HasFDerivAt (fun v => (p.1,v)) (ContinuousLinearMap.inr ℝ E V) p.2 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hf := (S.flow_diff.hasFDerivAt.comp p.2 hi).fst
  have he := S.de.hasFDerivAt.comp p.2 (S.dv.hasFDerivAt.const_smul τ)
  have ht : Tendsto (fun v => (τ,v)) (𝓝 p.2) (𝓝 (τ,p.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact DFunLike.congr_fun ((hf.congr_of_eventuallyEq (ht.eventually S.shoot)).unique he) v

def variation : Variation (fderiv ℝ κ p) (fderiv ℝ κ q) τ where
  L := fderiv ℝ S.flow p
  X := D.X
  J := fderiv ℝ S.exp (τ • S.vel p.2)
  a := fderiv ℝ S.vel p.2
  n := fderiv ℝ S.speed (S.vel p.2)
  u := S.vel p.2
  invariant := S.invariant
  kernel := D.kernel
  variation := S.vertical
  radial := S.radial
  unit := S.radial_speed
  normal := S.normal
  coords := injective_differential S.dv S.dr S.angles
  simple := injective_differential S.de S.dl S.simple

end Shooting
end
end OnePatch.Physical.Geometry.Contour
