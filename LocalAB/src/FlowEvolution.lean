import FlowPrep
import Mathlib.Analysis.ODE.Gronwall

/-! Reduce straightening to ordinary smooth dependence for an IVP.
The hypothesis does not require inverses, a flow law, any geometry,
or a preferred choice of strip. The velocity may be polynomially
unbounded in the original slope variable. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Set Filter Metric Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

open scoped NNReal

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Smooth dependence of solutions with arbitrary initial time. -/
def SmoothIVP (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∀ G : ℝ × Y → Y, ContDiff ℝ ∞ G → HasCompactSupport G →
    ∃ Φ : ℝ × ℝ × Y → Y, ContDiff ℝ ∞ Φ ∧ (∀ s y, Φ (s,s,y) = y) ∧
      ∀ s y t, HasDerivAt (fun r => Φ (s,r,y)) (G (t,Φ (s,t,y))) t

theorem ivp_inversion {G : ℝ × Y → Y} (hs : ContDiff ℝ ∞ G) (hk : HasCompactSupport G)
    {Φ : ℝ × ℝ × Y → Y} (start : ∀ s y, Φ (s,s,y) = y)
    (ode : ∀ s y t, HasDerivAt (fun r => Φ (s,r,y)) (G (t,Φ (s,t,y))) t)
    (s t : ℝ) (y : Y) : Φ (t,s,Φ (s,t,y)) = y := by
  have hd := contDiff_infty_iff_fderiv.mp hs
  obtain ⟨C,hC⟩ := hd.2.continuous.bounded_above_of_compact_support (hk.fderiv ℝ)
  have hl : LipschitzWith C.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le hd.1 fun p =>
      show ‖fderiv ℝ G p‖ ≤ (C.toNNReal:ℝ) from (hC p).trans (Real.le_coe_toNNReal _)
  have h : ∀ r : ℝ, LipschitzOnWith C.toNNReal (fun w => G (r,w)) univ := by
    intro r
    refine LipschitzOnWith.of_dist_le_mul fun u _ w _ => ?_
    simpa [Prod.dist_eq,max_eq_right (dist_nonneg (x := u) (y := w))] using hl.dist_le_mul (r,u) (r,w)
  have e := ODE_solution_unique_univ (v := fun r w => G (r,w)) (s := fun _ => univ)
    (t₀ := t) (f := fun r => Φ (t,r,Φ (s,t,y))) (g := fun r => Φ (s,r,y))
    h (fun r => ⟨ode _ _ r,mem_univ _⟩) (fun r => ⟨ode _ _ r,mem_univ _⟩) (start _ _)
  exact (congrFun e s).trans (start _ _)

theorem monomial_field_smooth (a : Monomial Y) : ContDiff ℝ ∞ a.X := by
  cases a with
  | horizontal j v c hc =>
    exact ((hc.comp contDiff_fst).mul (contDiff_snd.pow j)).smul contDiff_const
  | vertical j c hc =>
    exact ((hc.comp contDiff_fst).mul (contDiff_snd.pow j)).smul contDiff_const
  | source j c hc => exact contDiff_const

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem boxes_of_smooth_ode {J : Type*} [Fintype J]
    (spray : J → Monomial (Site V)) {O : Set (Site V)} (ho : IsOpen O) (hp : 0 ∈ O)
    (solve : SmoothIVP (Site V)) (z : ℝ)
    (speed : ∀ᶠ x : Site V × ℝ in 𝓝 (0,z), (field spray x).1.1.1 = 1) :
    Nonempty (Transport.Box (Site V) (O ×ˢ univ) (field spray) (adjoint spray)
      (fun x => x.1.1.1) (0,z)) := by
  have hX : ContDiff ℝ ∞ (field spray) := ContDiff.sum fun i _ => monomial_field_smooth (spray i)
  have hb : ContDiff ℝ ∞ (adjoint spray) := ContDiff.sum fun i _ => monomial_adjoint_smooth (spray i)
  let ι := fun x : Site V × ℝ => (x.1.1.1,splitSite x)
  have hv : ContDiff ℝ ∞ (@splitSite V) :=
    (contDiff_snd.prodMk contDiff_fst.fst.snd).prodMk contDiff_fst.snd
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Site V => joinSite p.1 p.2) :=
    ((contDiff_fst.prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd).prodMk
      contDiff_snd.fst.fst
  let ψ : ContDiffBump (ι (0,z)) := ⟨1,2,by norm_num,by norm_num⟩
  let G := fun p : ℝ × Site V => ψ p • splitSite (field spray (joinSite p.1 p.2))
  have hs : ContDiff ℝ ∞ G := ψ.contDiff.smul (hv.comp (hX.comp hu))
  have hk : HasCompactSupport G := ψ.hasCompactSupport.smul_right
  obtain ⟨Φ,hΦ,he,hd⟩ := solve G hs hk
  have hi := ivp_inversion hs hk he hd
  let X := fun x => joinSite 1 (G (ι x))
  let f : TransverseFlow X := {
    Φ := fun p => Φ (0,p.1,p.2)
    Ψ := fun p => Φ (p.1,0,p.2)
    smooth := hΦ.comp (contDiff_const.prodMk contDiff_id)
    inverse := hΦ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    left := fun t y => hi 0 t y
    right := fun t y => hi t 0 y
    speed := fun _ => Eventually.of_forall fun _ => rfl
    ode := fun _ => Eventually.of_forall fun x => by
      have h' := hd 0 (Φ (x.1.1.1,0,splitSite x)) x.1.1.1
      rw [hi] at h'
      exact h' }
  have ht : Continuous ι := (continuous_fst.fst.fst.prodMk hv.continuous)
  refine flow_strip ((ho.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩) rfl hb f.χ
    f.χ_smooth f.symm_smooth (fun _ => rfl) ?_
  filter_upwards [f.trajectory z,speed,(ht.tendsto (0,z)).eventually ψ.eventuallyEq_one]
    with x hx hspeed hψ
  have h : X x = field spray x := by
    change ψ (ι x) = 1 at hψ
    change joinSite 1 (ψ (ι x) • splitSite (field spray x)) = field spray x
    rw [hψ,one_smul,← hspeed]
    rfl
  rw [← h]
  exact hx

end
end OnePatch.Physical.Geometry.Contour
