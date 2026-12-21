import FlowStrip
import BaseScale

/-! An evolution for the transverse variables is independent of the
target patch and of the lower order term in the spray. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Set Filter Metric Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def joinSite (s : ℝ) (y : Site V) : Site V × ℝ :=
  (((s,y.1.2.1,y.1.2.2),y.2),y.1.1)

def splitSite (x : Site V × ℝ) : Site V :=
  ((x.2,x.1.1.2.1,x.1.1.2.2),x.1.2)

structure TransverseFlow (X : Site V × ℝ → Site V × ℝ) where
  Φ : ℝ × Site V → Site V
  Ψ : ℝ × Site V → Site V
  smooth : ContDiff ℝ ∞ Φ
  inverse : ContDiff ℝ ∞ Ψ
  left : ∀ t y, Ψ (t,Φ (t,y)) = y
  right : ∀ t y, Φ (t,Ψ (t,y)) = y
  speed : ∀ z : ℝ, ∀ᶠ x : Site V × ℝ in 𝓝 (0,z), (X x).1.1.1 = 1
  ode : ∀ z : ℝ, ∀ᶠ x : Site V × ℝ in 𝓝 (0,z),
    HasDerivAt (fun t => Φ (t,Ψ (x.1.1.1,splitSite x))) (splitSite (X x)) x.1.1.1

variable {X : Site V × ℝ → Site V × ℝ} (f : TransverseFlow X)

def TransverseFlow.χ : Site V × ℝ ≃ₜ ℝ × Site V where
  toFun x := (x.1.1.1,f.Ψ (x.1.1.1,splitSite x))
  invFun p := joinSite p.1 (f.Φ p)
  left_inv x := by
    change joinSite x.1.1.1 (f.Φ (x.1.1.1,f.Ψ (x.1.1.1,splitSite x))) = x
    rw [f.right]
    rfl
  right_inv := by
    rintro ⟨s,y⟩
    exact Prod.ext rfl (f.left s y)
  continuous_toFun := by
    have h := f.inverse.continuous
    unfold splitSite
    fun_prop
  continuous_invFun := by
    have h := f.smooth.continuous
    unfold joinSite
    fun_prop

theorem TransverseFlow.χ_smooth : ContDiff ℝ ∞ f.χ := by
  change ContDiff ℝ ∞ (fun x : Site V × ℝ => (x.1.1.1,f.Ψ (x.1.1.1,splitSite x)))
  have h : ContDiff ℝ ∞ (fun x : Site V × ℝ => x.1.1.1) :=
    contDiff_fst.fst.fst
  have g : ContDiff ℝ ∞ (@splitSite V) :=
    (contDiff_snd.prodMk contDiff_fst.fst.snd).prodMk contDiff_fst.snd
  exact h.prodMk (f.inverse.comp (h.prodMk g))

theorem TransverseFlow.symm_smooth : ContDiff ℝ ∞ f.χ.symm := by
  change ContDiff ℝ ∞ (fun p : ℝ × Site V => joinSite p.1 (f.Φ p))
  have h := f.smooth
  exact ((contDiff_fst.prodMk h.fst.snd).prodMk h.snd).prodMk h.fst.fst

theorem TransverseFlow.trajectory (z : ℝ) :
    ∀ᶠ x in 𝓝 ((0 : Site V),z),
      HasDerivAt (fun t => f.χ.symm (t,(f.χ x).2)) (X x) (f.χ x).1 := by
  filter_upwards [f.speed z, f.ode z] with x hx h
  have h₁ : HasDerivAt (fun t : ℝ => t) (X x).1.1.1 x.1.1.1 := by
    rw [hx]
    exact hasDerivAt_id' _
  exact ((h₁.prodMk h.fst.snd).prodMk h.snd).prodMk h.fst.fst

theorem monomial_adjoint_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Monomial E) : ContDiff ℝ ∞ a.b := by
  cases a with
  | horizontal j v c hc =>
    have hd := (contDiff_infty_iff_fderiv.mp hc).2
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow j).mul
      (Complex.ofRealCLM.contDiff.comp ((hd.comp contDiff_fst).clm_apply contDiff_const))
  | vertical j c hc =>
    exact ((Complex.ofRealCLM.contDiff.comp (hc.comp contDiff_fst)).mul contDiff_const).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow (j-1))
  | source j c hc =>
    exact ((hc.comp contDiff_fst).mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow j)).neg

theorem spray_boxes [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
    (spray : J → Monomial (Site V)) {O : Set (Site V)} (ho : IsOpen O) (hp : 0 ∈ O)
    (flow : TransverseFlow (field spray)) (z : ℝ) :
    Nonempty (Transport.Box (Site V) (O ×ˢ univ) (field spray) (adjoint spray)
      (fun x => x.1.1.1) (0,z)) := by
  have hb : ContDiff ℝ ∞ (adjoint spray) := ContDiff.sum fun i _ => monomial_adjoint_smooth (spray i)
  exact flow_strip ((ho.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩) rfl hb flow.χ
    flow.χ_smooth flow.symm_smooth (fun _ => rfl) (flow.trajectory z)

end
end OnePatch.Physical.Geometry.Contour
