import ChordPrep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! In polar coordinates the endpoint map already contains all the local
shooting data needed for the Jacobi argument. -/
namespace OnePatch.Physical.Geometry.Contour.TimeChart
open Filter Function Set Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : E × V → H} {p q : E × V}

/-- Endpoint of the lifted ray with prescribed initial angle and elapsed time. -/
def endpoint (C : TimeChart κ p) (D : TimeChart κ q) (z : ℝ × V) : E :=
  (D.lift (C.time (p.1,z.2) + z.1, κ (p.1,z.2))).1

/-- The auxiliary affine velocities only encode the radial and angular
directions. The only inverse function theorem is applied directly to
the endpoint map. Both signs of the elapsed time are allowed. -/
theorem shooting [CompleteSpace V] (C : TimeChart κ p) (D : TimeChart κ q) {τ : ℝ}
    (same : κ p = κ q) (elapsed : C.time p + τ = D.time q) (hne : τ ≠ 0)
    (hs : ContDiffAt ℝ ∞ (C.endpoint D) (τ,p.2))
    (hi : (fderiv ℝ (C.endpoint D) (τ,p.2)).IsInvertible) :
    Nonempty (Shooting C D τ) := by
  obtain ⟨J,hJ⟩ := hi
  have hd : HasFDerivAt (C.endpoint D) (J : (ℝ × V) →L[ℝ] E) (τ,p.2) := by
    rw [hJ]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  let K := hs.localInverse hd hn
  let vel := fun v : V => J (1,v)
  let speed := fun x : E => (J.symm x).1
  let read := fun x : E => (speed x)⁻¹ • (J.symm x).2
  let a := fun z : ℝ × V => z.1 • vel z.2
  let b := fun x : E => (speed x,read x)
  have ds (x : E) : DifferentiableAt ℝ speed x := J.symm.differentiableAt.fst
  have dr (x : E) (hx : speed x ≠ 0) : DifferentiableAt ℝ read x :=
    ((ds x).inv hx).smul J.symm.differentiableAt.snd
  have dv (v : V) : DifferentiableAt ℝ vel v :=
    J.differentiableAt.comp v ((differentiableAt_const _).prodMk differentiableAt_id)
  have da (z : ℝ × V) : DifferentiableAt ℝ a z :=
    differentiableAt_fst.smul ((dv _).comp z differentiableAt_snd)
  have unit (v : V) : speed (vel v) = 1 := by simp [speed,vel]
  have scale (r : ℝ) (v : V) : speed (r • vel v) = r := by simp [speed,vel]
  have ba (z : ℝ × V) (hz : z.1 ≠ 0) : b (a z) = z := by
    simp [b,a,read,speed,vel,inv_smul_smul₀ hz]
  have ab (x : E) (hx : speed x ≠ 0) : a (b x) = x := by
    change speed x • J (1, (speed x)⁻¹ • (J.symm x).2) = x
    rw [← map_smul,Prod.smul_mk,smul_inv_smul₀ hx,smul_eq_mul,mul_one]
    exact J.apply_symm_apply x
  let w := τ • vel p.2
  have hw : speed w ≠ 0 := (scale _ _).trans_ne hne
  have hb : b w = (τ,p.2) := ba (τ,p.2) hne
  have db : DifferentiableAt ℝ b w := (ds w).prodMk (dr w hw)
  have dl : DifferentiableAt ℝ K (C.endpoint D (b w)) := by
    rw [hb]
    exact (hs.to_localInverse hd hn).differentiableAt hn
  have hc : Tendsto b (𝓝 w) (𝓝 (τ,p.2)) := by
    rw [← hb]
    exact db.continuousAt
  refine ⟨{
    vel := vel
    read := read
    speed := speed
    exp := C.endpoint D ∘ b
    log := a ∘ K
    same := same
    elapsed := elapsed
    dv := dv _
    dr := dr _ ((unit _).trans_ne one_ne_zero)
    ds := ds _
    de := DifferentiableAt.comp w (by rw [hb]; exact hd.differentiableAt) db
    dl := (da _).comp _ dl
    angles := Eventually.of_forall fun v => by simp [read,unit,vel,speed]
    unit := Eventually.of_forall unit
    positive := Eventually.of_forall fun r => scale r _
    simple := ?_
    shoot := ?_ }⟩
  · have hK : ∀ᶠ z in 𝓝 (τ,p.2), K (C.endpoint D z) = z :=
      (hs.hasStrictFDerivAt' hd hn).eventually_left_inverse
    filter_upwards [hc.eventually hK,(ds w).continuousAt.eventually_ne hw] with x hx hx'
    exact (congrArg a hx).trans (ab x hx')
  · have ht : ∀ᶠ z in 𝓝 (τ,p.2), z.1 ≠ 0 := continuousAt_fst.eventually_ne hne
    filter_upwards [ht] with z hz
    exact congrArg (C.endpoint D) (ba z hz)

end
end OnePatch.Physical.Geometry.Contour.TimeChart
