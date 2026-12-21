import MarkedTransport
import ComplexPatch
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {U : CSite V → ℝ →ᵇ ℂ} {H : Site V → ℂ → ℂ} {r ρ : ℝ}
    {F : Space V → ℝ × V → ℂ} {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {s : Form (Phase V) ι} {i : Index V a₀} {x : Coord V}
    {y : Site V} {z : ℂ}
open Laurent.Circle
open scoped ENat

theorem SlopeData.tail_derivative (g : SlopeData T ρ r F P H)
    (hy : y ∈ ball 0 r) {t : ℝ} (ht : T/4 < t) (v : Site V × ℝ) :
    fderiv ℝ (fun p => H p (t:ℂ)) y v.1 + (v.2:ℂ)*deriv (H y) t =
      fderiv ℝ (affineLift F) (y,t) v := by
  have ht' : T/4 < ‖(t:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans_le (le_abs_self _)
  have he : affineLift F =ᶠ[𝓝 (y,t)] fun p => H p.1 p.2 := by
    filter_upwards [(isOpen_ball.prod isOpen_Ioi).mem_nhds
      (show (y,t) ∈ ball 0 r ×ˢ Ioi (T/4) from ⟨hy,ht⟩)] with p hp
    exact g.agree _ hp.1 _ hp.2
  have hd : DifferentiableAt ℝ (affineLift F) (y,t) := by
    have hf := (g.smooth y hy _ ht').differentiableAt (by simp)
    have hl : DifferentiableAt ℝ (fun p : Site V × ℝ => (p.1,(p.2:ℂ))) (y,t) :=
      differentiableAt_fst.prodMk (Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd)
    exact (hf.comp (y,t) (f := fun p : Site V × ℝ => (p.1,(p.2:ℂ))) hl).congr_of_eventuallyEq he
  have he₁ : (fun b => H b t) =ᶠ[𝓝 y] affineLift F ∘ (fun b => (b,t)) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually he).mono fun _ h => h.symm
  have he₂ : (fun b => H y (b:ℝ)) =ᶠ[𝓝 t] affineLift F ∘ (fun b => (y,b)) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually he).mono fun _ h => h.symm
  have dx : fderiv ℝ (fun b => H b t) y v.1 = fderiv ℝ (affineLift F) (y,t) (v.1,0) := by
    rw [he₁.fderiv_eq,(hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).fderiv]
    rfl
  have dt : deriv (H y) t = fderiv ℝ (affineLift F) (y,t) (0,1) := by
    have h : HasDerivAt (fun b : ℝ => (y,b)) (0,1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
    exact (g.holo y hy _ ht').hasDerivAt.comp_ofReal.unique
      ((hd.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq he₂)
  rw [dx,dt,← Complex.real_smul,← map_smul,← map_add]
  simp

theorem SlopeData.tail_projective (g : SlopeData T ρ r F P H)
    (hy : y ∈ ball 0 r) {Γ : Acceleration V}
    {B : Space V → Space V →ₗ[ℝ] Space V →ₗ[ℝ] ℂ}
    (h : MarkedEquation r F Γ B) :
    ∀ᶠ t : ℝ in atTop,
      let A := diagonalAcceleration Γ y.1 (1,t,y.2)
      let p := projectiveField (y,t) A
      fderiv ℝ (fun b => H b (t:ℂ)) y p.1 + (p.2:ℂ)*deriv (H y) t +
        (A.1:ℂ) * H y t = B y.1 (1,t,y.2) (1,t,y.2) := by
  filter_upwards [h.cone y hy,eventually_gt_atTop (T/4)] with t h' ht
  intro A p
  rw [g.tail_derivative hy ht p,← g.agree y hy t ht]
  exact (projective_chain_rule h'.1 _).trans h'.2

end
end OnePatch.Physical.Geometry.Contour
