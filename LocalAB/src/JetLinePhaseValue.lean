import JetLinePhase

/-! Evaluate the actual phase on the real diameter, and verify the
uniform smallness criteria on either integration set. -/
namespace OnePatch.Physical.Geometry.Contour
open Boxes Topology Concrete Filter Set Metric MeasureTheory Reflected Complex
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [Fintype ι] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ c M σ q δ A h τ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {u : V} {D : Set (Phase V)}


omit [MeasurableSpace V] [Fintype ι] [DecidableEq ι] in
theorem jet_translated_mem (hc : 0 < c) (hb : δ*A ≤ c)
    (hΛ : omega V c c 7 ⊆ Λ) {p : Phase V}
    (hp : p ∈ closedOmega V c (δ*A) (33/16)) (ht : |τ| ≤ 1) (hu : ‖u‖ ≤ 1)
    {y : ℝ} (hy : |y| < c/4) : p + y • (Boxes.shift τ u,(0:V)) ∈ Λ := by
  obtain ⟨eq,hl⟩ := good_displacement (good_pair ht hu) y
  rw [eq]
  apply hΛ
  have h₁ := shift_wide hc (by linarith : (33/16)*c ≤ 3*c) _
    (hl.trans (by linarith : |y| ≤ c)) hp.1
  refine ⟨ball_subset_ball (by linarith : 6*c ≤ 7*c) h₁,?_⟩
  change p.2 + 0 ∈ ball (0 : V) (7*c)
  rw [add_zero]
  exact closedBall_subset_ball (by linarith : 33/16*(δ*A) < 7*c) hp.2

omit [MeasurableSpace V] [Fintype ι] [DecidableEq ι] [NormedSpace ℝ V] in
theorem jet_box_three (hc : 0 < c) (hb : 0 < δ*A) :
    closedOmega V c (δ*A) (33/16) ⊆ omega V c (δ*A) 3 :=
  prod_mono (closedBall_subset_ball (by linarith : 33/16*c < 3*c))
    (closedBall_subset_ball (by linarith : 33/16*(δ*A) < 3*(δ*A)))

theorem phaseLine_small (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hc : 0 < c) (hc' : c ≤ 1/200) (hb : 0 < δ*A) (hb' : δ*A ≤ c)
    (hs : D ⊆ closedOmega V c (δ*A) (33/16)) (ht : |τ| ≤ 1) (hu : ‖u‖ ≤ 1) :
    Reflected.Small (phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u)) := by
  have h (x : D) := jet_box_three hc hb (hs x.property)
  have hi (x : D) := r.contains (h x)
  refine ⟨by simpa [phaseLine,Real.norm_eq_abs] using ht,
    fun j => (r.coords.component u j).trans hu,?_,?_,?_,?_,hp.phase.small.size⟩
  · intro x
    change ‖x.val.1.2.2.2.2 - 1‖ ≤ 1/2
    rw [Real.norm_eq_abs]
    exact ((mem_Q _ _).mp (h x).1).2.2.2.2.le.trans (by linarith)
  · intro j x
    exact (r.coords.slope (hi x) (h x) j).trans (by linarith)
  · intro x
    have hh := hp.phase.small.displacement _ (hi x)
    have hr := (Complex.abs_re_le_norm _).trans hh
    rw [Complex.sub_re,Complex.one_re] at hr
    exact hr
  intro x
  obtain ⟨hS,hY,hZ,_⟩ := (mem_Q _ _).mp (h x).1
  change ‖x.val.1.1^2 + x.val.1.2.1^2 + ‖x.val.1.2.2.1‖^2‖ ≤ 1
  rw [Real.norm_of_nonneg (by positivity)]
  have hs' := pow_le_pow_left₀ (abs_nonneg _) (hS.le.trans (by linarith : 3*c ≤ 1/2)) 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) (hY.le.trans (by linarith : 3*c ≤ 1/2)) 2
  rw [sq_abs] at hs' hy'
  linarith only [hs',hy',pow_le_pow_left₀ (norm_nonneg _)
    (hZ.le.trans (by linarith : 3*c ≤ 1/2)) 2]

theorem phaseLine_value (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hw : W = a.a.weight (q*c^2 : ℝ) δ A φ₀)
    {p : D} (hx : p.val ∈ Λ) {y : ℝ}
    (ht : p.val + y • (Boxes.shift τ u,(0:V)) ∈ Λ) :
    W.val (p.val + y • (Boxes.shift τ u,(0:V))) =
      (((Reflected.W (phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u)) q (y,p)).re +
        q*c^2*(‖p.val.2‖/(δ*A))^2 : ℝ) : ℂ) := by
  let l := phaseLine D s a S Y Z u₀ z₀ y₀ d₀ τ (e u)
  let x := p.val + y • (Boxes.shift τ u,(0:V))
  have hr : s.r.val x = Reflected.radial l (y,p) := by
    rw [r.rr x ht]
    simp [x,Boxes.shift,Reflected.radial,l,phaseLine]
  have hE : (cellEnergy S Y Z).val x = (l.E p : ℂ) := by
    rw [r.energy_real ht]
    simp [x,Boxes.shift,l,phaseLine]
  have hP : (Physical.penalty a.a s.r (cellEnergy S Y Z)).val x =
      Reflected.penalty l (y,p) := by
    change (s.r.val x - 1)^2 + (cellEnergy S Y Z).val x +
      (∑ i, (complexSlope a.a i)^2 : Coef (Phase V)).val x = _
    rw [eval_sum_sq,hr,hE]
    unfold Reflected.penalty
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z : ℂ => z^2) (phaseLine_slope r hx ht j)
  have he : φ₀.val x = ((Reflected.W l q (y,p)).re : ℂ) := by
    rw [hp.phase.identity _ ht,hr,hP,phaseLine_den r hx ht]
    rfl
  rw [hw]
  change φ₀.val x + (((q*c^2:ℝ):ℂ) / ((δ:ℂ)*(A:ℂ))^2) * a.a.betaSq.val x = _
  rw [he,r.beta ht,show x.2 = p.val.2 by simp [x]]
  unfold l
  push_cast
  rw [div_pow]
  ring

end
end OnePatch.Physical.Geometry.Contour
