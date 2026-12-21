import KCone

/-! Transfer to the real tail by changing the homogeneous coordinate.
The base derivative and derivative in the complex tail variable then
separate on the positive real axis. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 175000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    {F : Space V → ℝ × V → ℂ} {T r ρ : ℝ}
    {Γ : Acceleration V} {B : Space V → Space V [×(k+1)]→L[ℝ] ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {H : Site V → ℂ → ℂ} {y : Site V}

theorem degreeTail_chain_rule {x : Space V} {b : V} {t : ℝ}
    (hd : DifferentiableAt ℝ (degreeCone k F) (x,1,t,b)) (A : Space V) :
    fderiv ℝ (degreeTail k F) ((x,b),t) (projectiveField ((x,b),t) A) +
        ((k : ℂ) * (A.1:ℂ)) * degreeTail k F ((x,b),t) =
      fderiv ℝ (degreeCone k F) (x,1,t,b) ((1,t,b),A) := by
  let p : Site V × ℝ := ((x,b),t)
  let L : Site V × ℝ → Space V × Space V :=
    fun w => (w.1.1,(0,w.2,w.1.2))
  let hs := hasFDerivAt_id (𝕜 := ℝ) p
  have e := (hd.hasFDerivAt.comp p (hs.fst.fst.prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) p).prodMk (hs.snd.prodMk hs.fst.snd)))).fderiv
  have heq : degreeTail k F = (degreeCone k F) ∘
      fun y : Site V × ℝ => (y.1.1,1,y.2,y.1.2) := funext (degreeTail_eq k F)
  have de (w : Site V × ℝ) : fderiv ℝ (degreeTail k F) p w =
      fderiv ℝ (degreeCone k F) (x,1,t,b) (L w) := by
    rw [heq]
    exact DFunLike.congr_fun e w
  have split : ((1,t,b),A) = L (projectiveField p A) +
      A.1 • ((0,(1,t,b)) : Space V × Space V) := by
    ext <;> simp [projectiveField,L,p]
  rw [de,split,map_add,map_smul,degreeCone_euler hd,Complex.real_smul,degreeTail_eq]
  dsimp only
  ring

theorem TensorMarkedEquation.real (h : TensorMarkedEquation k r F Γ B)
    (hy : y ∈ ball 0 r) :
    ∀ᶠ t : ℝ in atTop,
      let A := diagonalAcceleration Γ y.1 (1,t,y.2)
      let p := projectiveField (y,t) A
      fderiv ℝ (degreeTail k F) (y,t) p + ((k:ℂ)*(A.1:ℂ))*degreeTail k F (y,t) =
        B y.1 (fun _ => (1,t,y.2)) := by
  have hb : y.1 ∈ ball 0 r := by
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hy ⊢
    exact hy.1
  have ht : Tendsto (fun t : ℝ => t⁻¹ • ((1,y.2) : ℝ × V)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul
      (tendsto_const_nhds (x := ((1,y.2) : ℝ × V)))
  filter_upwards [ht.eventually (h y.1 hb),eventually_gt_atTop (0:ℝ)] with t he hp
  have hd := degreeCone_equation (z := (y.1,1,t,y.2)) (Γ := Γ) (F := F) (B := B)
    hp.ne' he.1 he.2
  exact (degreeTail_chain_rule hd.1 _).trans hd.2

theorem DegreeSlopeData.tail_derivative (g : DegreeSlopeData k T ρ r F P H)
    (hy : y ∈ ball 0 r) {t : ℝ} (ht : T/4 < t) (v : Site V × ℝ) :
    fderiv ℝ (fun p => H p (t:ℂ)) y v.1 + (v.2:ℂ)*deriv (H y) t =
      fderiv ℝ (degreeTail k F) (y,t) v := by
  have ht' : T/4 < ‖(t:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans_le (le_abs_self _)
  have he : degreeTail k F =ᶠ[𝓝 (y,t)] fun p => H p.1 p.2 := by
    filter_upwards [(isOpen_ball.prod isOpen_Ioi).mem_nhds
      (show (y,t) ∈ ball 0 r ×ˢ Ioi (T/4) from ⟨hy,ht⟩)] with p hp
    exact g.agree _ hp.1 _ hp.2
  have hd : DifferentiableAt ℝ (degreeTail k F) (y,t) := by
    have hf := (g.smooth y hy _ ht').differentiableAt (by simp)
    have hl : DifferentiableAt ℝ (fun p : Site V × ℝ => (p.1,(p.2:ℂ))) (y,t) :=
      differentiableAt_fst.prodMk (Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd)
    exact (hf.comp (y,t) (f := fun p : Site V × ℝ => (p.1,(p.2:ℂ))) hl).congr_of_eventuallyEq he
  have he₁ : (fun b => H b t) =ᶠ[𝓝 y] degreeTail k F ∘ (fun b => (b,t)) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually he).mono fun _ h => h.symm
  have he₂ : (fun b => H y (b:ℝ)) =ᶠ[𝓝 t] degreeTail k F ∘ (fun b => (y,b)) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually he).mono fun _ h => h.symm
  have dx : fderiv ℝ (fun b => H b t) y v.1 = fderiv ℝ (degreeTail k F) (y,t) (v.1,0) := by
    rw [he₁.fderiv_eq,(hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).fderiv]
    rfl
  have dt : deriv (H y) t = fderiv ℝ (degreeTail k F) (y,t) (0,1) := by
    have h : HasDerivAt (fun b : ℝ => (y,b)) (0,1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
    exact (g.holo y hy _ ht').hasDerivAt.comp_ofReal.unique
      ((hd.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq he₂)
  rw [dx,dt,← Complex.real_smul,← map_smul,← map_add]
  simp

theorem DegreeSlopeData.tail_projective (g : DegreeSlopeData k T ρ r F P H)
    (hy : y ∈ ball 0 r) (h : TensorMarkedEquation k r F Γ B) :
    ∀ᶠ t : ℝ in atTop,
      let A := diagonalAcceleration Γ y.1 (1,t,y.2)
      let p := projectiveField (y,t) A
      fderiv ℝ (fun b => H b (t:ℂ)) y p.1 + (p.2:ℂ)*deriv (H y) t +
        ((k:ℂ)*(A.1:ℂ)) * H y t = B y.1 (fun _ => (1,t,y.2)) := by
  filter_upwards [h.real hy,eventually_gt_atTop (T/4)] with t h' ht
  intro A p
  rw [g.tail_derivative hy ht p,← g.agree y hy t ht]
  exact h'

end
end OnePatch.Physical.Geometry.Contour
