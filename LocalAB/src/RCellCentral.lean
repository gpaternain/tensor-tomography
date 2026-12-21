import JetLinePhaseReal
import TraceCell

/-! Local denominator estimates and holomorphy of the unpenalized
central weight on the full fixed-width domain. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable [MeasurableSpace V] [DecidableEq ι]
  {μ : Measure (Phase V)} {Λ : Set (Phase V)} {s : Form (Phase V) ι}
  {β : ι → Phase V} {a : Chart μ Λ s β}
  {S Y φ φ₀ W : Coef (Phase V)} {Z : ι → Coef (Phase V)}
  {u₀ z₀ : ι → ℝ} {y₀ d₀ σ : ℝ} {e : V →ₗ[ℝ] (ι → ℝ)}
  {p : Phase V}


theorem central_bound (r : WideInput a S Y Z u₀ z₀ y₀ d₀ c M σ δ A (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q)
    (hx : p ∈ Λ) :
    ‖central a S Y Z u₀ z₀ y₀ d₀ p‖ ≤ 64 := by
  have hd := hp.phase.small.lower hx
  have hr : ‖s.r.val p‖ ≤ 2 := by
    linarith only [r.rr p hx,norm_sub_norm_le (s.r.val p) (1:ℂ),norm_one (α := ℂ)]
  rw [central,norm_div,norm_pow,norm_pow,div_le_iff₀ (pow_pos (by linarith : 0 <
    ‖(denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀).val p‖) 4)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2,pow_le_pow_left₀ (by norm_num) hd 4]

theorem central_smooth (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q) (hx : p ∈ Λ) :
    ContDiffAt ℝ ∞ (central a S Y Z u₀ z₀ y₀ d₀) p := by
  let D := denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀
  have hd : D.val p ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (hp.phase.small.lower hx))
  change ContDiffAt ℝ ∞ (fun x => s.r.val x ^ 2 / D.val x ^ 4) p
  simp_rw [div_eq_mul_inv]
  exact ((coeff_smooth s.r).contDiffAt.pow 2).mul
    (((coeff_smooth D).contDiffAt.pow 4).inv (pow_ne_zero 4 hd))

theorem central_vertical (r : BoxCoordinates a S Y Z (e : V → ι → ℝ))
    (hp : PhaseResult a S Y Z u₀ z₀ y₀ d₀ φ φ₀ q) (hx : p ∈ Λ) (u : V) :
    DifferentiableAt ℂ (fun z => central a S Y Z u₀ z₀ y₀ d₀ (verticalShift u z p)) 0 := by
  let D := denominator a.a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀
  let b := fun (j : ι) (z : ℂ) => (complexSlope a.a j).val p + z * (e u j : ℂ)
  let l := fun z : ℂ => (lineCentre e u₀ z₀ y₀ d₀ p : ℂ) -
    ∑ j, (2 * (u₀ j : ℂ) * b j z + (d₀:ℂ) * (b j z)^2)
  have h₀ : verticalShift u 0 p = p := by simp [verticalShift,Boxes.shift]
  have hm : ∀ᶠ z in 𝓝 (0:ℂ), verticalShift u z p ∈ Λ :=
    (show Continuous (fun z => verticalShift u z p) by unfold verticalShift Boxes.shift; fun_prop)
      |>.continuousAt.eventually (hp.phase.cell.eventually_mem (show verticalShift u 0 p ∈ Λ by rwa [h₀]))
  have hs : (fun z => D.val (verticalShift u z p)) =ᶠ[𝓝 (0:ℂ)] l := by
    filter_upwards [hm] with z hz
    have hb (j : ι) : (complexSlope a.a j).val (verticalShift u z p) = b j z := by
      change (a.a.u j).val _ + Complex.I * (a.a.β j).val _ =
        ((a.a.u j).val p + Complex.I * (a.a.β j).val p) + z * (e u j:ℂ)
      rw [r.uu j _ hz,r.bb j _ hz,r.uu j _ hx,r.bb j _ hx]
      simp [verticalShift,Boxes.shift,map_add,map_smul]
      conv_rhs => rw [← Complex.re_add_im z]
      ring
    unfold D l
    rw [denominator_value,centre_value r hz]
    simp_rw [hb]
    simp [lineCentre,verticalShift,Boxes.shift]
  have hd : l 0 ≠ 0 := by
    rw [← hs.eq_of_nhds,h₀]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hp.phase.small.lower hx))
  have hl : DifferentiableAt ℂ l 0 := by unfold l b; fun_prop
  apply ((differentiableAt_const ((p.1.2.2.2.2 : ℂ)^2)).div (hl.pow 4)
    (pow_ne_zero 4 hd)).congr_of_eventuallyEq
  filter_upwards [hm,hs] with z hz he
  change s.r.val (verticalShift u z p)^2 / D.val (verticalShift u z p)^4 = _
  rw [he,r.rr _ hz]
  simp [verticalShift,Boxes.shift]

end
end OnePatch.Physical.Geometry.Contour
