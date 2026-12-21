import RCellTuple
import RCellOperator

/-! The Cauchy–Riemann equation in every transverse direction is stable
under all the operations in the physical spray. -/
namespace OnePatch.Physical.Geometry.Contour.BoxFrame
open Boxes Concrete Set Metric MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 190000

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (Phase V)} {f g : Phase V → ℂ} {h : ℝ}

structure CR (D : Set (Phase V)) (f : Phase V → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  cr : ∀ x ∈ D, ∀ u : V, partialD (0,u) f x = Complex.I * partialD (Boxes.slope u) f x

namespace CR

theorem add (hf : CR D f) (hg : CR D g) : CR D (fun x => f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth,?_⟩
  intro x hx u
  change partialD _ (f+g) _ = _ * partialD _ (f+g) _
  rw [partial_add hf.smooth hg.smooth,partial_add hf.smooth hg.smooth,
    Pi.add_apply,Pi.add_apply,hf.cr x hx,hg.cr x hx,mul_add]

theorem mul (hf : CR D f) (hg : CR D g) : CR D (fun x => f x * g x) := by
  refine ⟨hf.smooth.mul hg.smooth,?_⟩
  intro x hx u
  change partialD _ (f*g) _ = _ * partialD _ (f*g) _
  simp only [partial_mul hf.smooth hg.smooth,Pi.add_apply,Pi.mul_apply,hf.cr x hx,hg.cr x hx]
  ring

theorem const (z : ℂ) : CR D (fun _ => z) := by
  refine ⟨contDiff_const,?_⟩
  intro x hx u
  simp [partialD]

theorem scale (hf : CR D f) (z : ℂ) : CR D (fun x => z * f x) := (const z).mul hf

theorem neg (hf : CR D f) : CR D (fun x => -f x) := by
  simpa using hf.scale (-1)

theorem sub (hf : CR D f) (hg : CR D g) : CR D (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum [Fintype ι] {F : ι → Phase V → ℂ} (hf : ∀ i, CR D (F i)) :
    CR D (fun x => ∑ i, F i x) := by
  classical
  suffices ∀ t : Finset ι, CR D (fun x => ∑ i ∈ t, F i x) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using (const (D := D) 0)
  | @insert k t h ih => simpa only [Finset.sum_insert h] using (hf k).add ih

theorem sum_coef [Fintype ι] {F : ι → Coef (Phase V)} (hf : ∀ i, CR D (F i).val) :
    CR D (∑ i, F i : Coef (Phase V)).val := by
  have he : (∑ i, F i : Coef (Phase V)).val = fun x => ∑ i, (F i).val x := by
    funext x
    let ev := (LinearMap.proj x : (Phase V → ℂ) →ₗ[ℂ] ℂ).comp
      (Concrete.smooth (Phase V)).toSubmodule.subtype
    exact map_sum ev F Finset.univ
  rw [he]
  exact sum hf

theorem derivative (hf : CR D f) (ho : IsOpen D) (v : Phase V) : CR D (partialD v f) := by
  refine ⟨partial_smooth hf.smooth v,?_⟩
  intro x hx u
  have e : partialD (0,u) f =ᶠ[𝓝 x] Complex.I • partialD (Boxes.slope u) f :=
    (ho.eventually_mem hx).mono fun y hy => hf.cr y hy u
  rw [interchange hf.smooth (0,u) v,interchange hf.smooth (Boxes.slope u) v]
  have he : partialD v (partialD (0,u) f) x =
      partialD v (Complex.I • partialD (Boxes.slope u) f) x :=
    DFunLike.congr_fun e.fderiv_eq v
  rw [he,partial_smul (partial_smooth hf.smooth _)]
  rfl

theorem op (hf : CR D f) (ho : IsOpen D) (h : ℝ) (v : Phase V) : CR D (cellD h v f) :=
  (hf.derivative ho v).scale _

theorem iter (hf : CR D f) (ho : IsOpen D) (h : ℝ) (v : Phase V) (m : ℕ) :
    CR D ((cellD h v)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.op ho h v

theorem operator [Fintype ι] (hf : CR D f) (ho : IsOpen D) (s : Form (Phase V) ι)
    (hr : CR D s.r.val) (hb : ∀ j, CR D (s.b j).val) (hq : ∀ j, CR D (s.q j).val)
    (hg : ∀ j, CR D (s.g j).val) (hc : ∀ j, CR D (s.c j).val) (h : ℝ) :
    CR D (cellOperator s h f) := by
  unfold cellOperator
  apply add
  · apply add
    · apply add
      · apply add
        · exact (hf.op ho h s.S).add (((hf.op ho h s.Y).iter ho h s.T 1).scale _)
        · exact sum (fun i => (hb i).mul (hf.op ho h (s.Z i)))
      · exact sum (fun j => (hq j).mul ((hr.mul hf).iter ho h s.T j.val))
    · exact sum (fun j => (hg j).mul ((hf.op ho h (s.U j.1)).iter ho h s.T j.2.val))
  · exact sum (fun j => (hc j).mul (hf.iter ho h s.T j.val))

end CR
end
end OnePatch.Physical.Geometry.Contour.BoxFrame
