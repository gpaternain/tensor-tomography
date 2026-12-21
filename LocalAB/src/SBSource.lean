import SCDeriv

/-! Horizontal derivatives of the normalized transport source are quadratic
in velocity at each point in the closure of the region covered by rays. -/
namespace OnePatch.Physical.Geometry.Contour.BoundaryJet
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E × Vel E → ℝ} {f : E → RankTwo.Tensor E}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

private theorem fixed_velocity {D : E × E → ℝ} {A : E → RankTwo.Tensor E}
    (hD : ∀ z : E × E, z.2 ≠ 0 → ContDiffAt ℝ ∞ D z) (hA : ContDiff ℝ ∞ A)
    (ho : IsOpen O) (hd : ∀ y ∈ O, ∀ v : Vel E, D (y,v.val) = diag (A y) v.val)
    (n : ℕ) (e : E) (v : Vel E) {x : E} (hx : x ∈ closure O) :
    iteratedFDeriv ℝ n D (x,v.val) (fun _ => (e,0)) =
      diag (iteratedFDeriv ℝ n A x (fun _ => e)) v.val := by
  have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
  let B := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ (fun _ => v.val)
  let C := fun n => ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E) ℝ (fun _ => (e,0))
  let R := fun n => ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) (RankTwo.Tensor E)
    (fun _ => e)
  let ι := fun y : E => (y,v.val)
  have hι : ∀ y, HasFDerivAt ι ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) y :=
    fun y => (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const v.val y)
  let F := fun n => (C n) ∘ iteratedFDeriv ℝ n D ∘ ι
  let G := fun n => B ∘ (R n) ∘ iteratedFDeriv ℝ n A
  have h₁ (n : ℕ) (y : E) : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n D) (ι y) :=
    (hD _ hn).iteratedFDeriv_right (i := n) (m := ∞) (by norm_cast)
  have h₂ (n : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ n A) :=
    hA.iteratedFDeriv_right (i := n) (m := ∞) (by norm_cast)
  have he (k : ℕ) : EqOn (F k) (G k) O := by
    induction k with
    | zero => exact fun y hy => hd y hy v
    | succ k ih =>
      intro y hy
      have d₁ := (C k).hasFDerivAt.comp y
        (((h₁ k y).differentiableAt (by simp)).hasFDerivAt.comp y (hι y))
      have d₂ := B.hasFDerivAt.comp y ((R k).hasFDerivAt.comp y
        (((h₂ k).differentiable (by simp)) y).hasFDerivAt)
      have h : F k =ᶠ[𝓝 y] G k := (ho.eventually_mem hy).mono fun _ hz => ih hz
      exact DFunLike.congr_fun (d₁.unique (d₂.congr_of_eventuallyEq h)) e
  have hF : Continuous (F n) := continuous_iff_continuousAt.mpr fun y =>
    (C n).continuous.continuousAt.comp ((h₁ n y).continuousAt.comp (hι y).continuousAt)
  have hG : Continuous (G n) := B.continuous.comp ((R n).continuous.comp (h₂ n).continuous)
  exact closure_minimal (s := O) (t := {y | F n y = G n y})
    (fun _ hy => he n hy) (isClosed_eq hF hG) hx

private theorem smooth_comp_left {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (L : A →L[ℝ] B)
    {f : E → A} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => L (f y)) := L.contDiff.comp h

private theorem connection_smooth {a : E → Form E}
    (ha : ContDiff ℝ ∞ a) (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ) :
    ContDiff ℝ ∞ (connectionTensor g a) := by
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (1+1) => E)
    ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiff ℝ ∞ (fun y => ContinuousLinearMap.compL ℝ E E ℝ (a y)) :=
    smooth_comp_left (A := E →L[ℝ] ℝ) (B := (E →L[ℝ] E) →L[ℝ] E →L[ℝ] ℝ)
      (ContinuousLinearMap.compL ℝ E E ℝ) ha
  exact L.contDiff.comp (contDiff_const.clm_comp
    (((ha.fderiv_right (m := ∞) (by simp)).clm_comp hσ).sub (h.clm_comp hΓ)))

/-- Each horizontal derivative of the source at a boundary point is
the diagonal of a single rank-two tensor, independent of the velocity. -/
theorem source (P : SmoothPrimitive u) (s : Sampler E 1)
    (hg : Geodesic γ g) (cover : Covers γ O) (ho : IsOpen O)
    (hf : ContDiff ℝ ∞ f) (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ closure O) (n : ℕ) (e : E) :
    ∃ Q : RankTwo.Tensor E, ∀ v : Vel E,
      iteratedFDeriv ℝ n (fun z : E × E =>
        fderiv ℝ (P.normalize s).U z (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2))
        (x,v.val) (fun _ => (e,0)) = diag Q v.val := by
  let b : E → E [×1]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  let a := (continuousMultilinearCurryFin1 ℝ E ℝ) ∘ b
  have hb : ContDiff ℝ ∞ b :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun v => (P.samples v).contDiffAt
  have ha : ContDiff ℝ ∞ a :=
    (continuousMultilinearCurryFin1 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hb
  let A := fun x => f x - connectionTensor g a x
  let D := fun z : E × E => fderiv ℝ (P.normalize s).U z
    (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2)
  have hA : ContDiff ℝ ∞ A := hf.sub (connection_smooth ha hσ hΓ)
  have hD (z : E × E) (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ D z := by
    exact (((P.normalize s).smooth z hz).fderiv_right (m := ∞) (by simp)).clm_apply
      ((((hσ.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd)).prodMk
        ((((hΓ.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg))
  have hd (y : E) (hy : y ∈ O) (v : Vel E) : D (y,v.val) = diag (A y) v.val := by
    have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
    have du := ((P.smooth (y,v.val) hn).differentiableAt (by simp)).hasFDerivAt
    have hda := (((ha.comp (contDiff_fst (F := E))).differentiable (by simp)) (y,v.val)).hasFDerivAt
    have da := HasFDerivAt.clm_apply (𝕜 := ℝ) (E := E × E) (G := E) (H := ℝ)
      hda hasFDerivAt_snd
    have hcomp : fderiv ℝ (a ∘ Prod.fst) (y,v.val) =
        (fderiv ℝ a y).comp (ContinuousLinearMap.fst ℝ E E) := by
      rw [fderiv_comp _ (ha.differentiable (by simp) _) differentiableAt_fst, fderiv_fst]
    change fderiv ℝ (fun z : E × E => P.U z - (a ∘ Prod.fst) z z.2) (y,v.val)
      (g.σ y v.val,-g.Γ y v.val v.val) =
      diag (f y) v.val - diag (connectionTensor g a y) v.val
    rw [(du.sub da).fderiv,ContinuousLinearMap.sub_apply,P.ray_deriv hg cover hc hp hy,connection_diag]
    rw [hcomp]
    congr 1
    change a y (-g.Γ y v.val v.val) + fderiv ℝ a y (g.σ y v.val) v.val = _
    rw [map_neg,add_comm,← sub_eq_add_neg]
    rfl
  exact ⟨_,fun v => fixed_velocity hD hA ho hd n e v hx⟩

end
end OnePatch.Physical.Geometry.Contour.BoundaryJet
