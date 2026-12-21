import KPrimitive

/-! Horizontal derivatives of the transported remainder at boundary points. -/
namespace OnePatch.Physical.Geometry.Contour.BoundaryJet
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E × Vel E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

private theorem fixed_tensor_velocity {D : E × E → ℝ} {A : E → E [×(k+1)]→L[ℝ] ℝ}
    (hD : ∀ z : E × E, z.2 ≠ 0 → ContDiffAt ℝ ∞ D z) (hA : ContDiff ℝ ∞ A)
    (ho : IsOpen O) (hd : ∀ y ∈ O, ∀ v : Vel E, D (y,v.val) = diag (A y) v.val)
    (n : ℕ) (e : E) (v : Vel E) {x : E} (hx : x ∈ closure O) :
    iteratedFDeriv ℝ n D (x,v.val) (fun _ => (e,0)) =
      diag (iteratedFDeriv ℝ n A x (fun _ => e)) v.val := by
  have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
  let B := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (k+1) => E) ℝ (fun _ => v.val)
  let C := fun n => ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E × E) ℝ (fun _ => (e,0))
  let R := fun n => ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) (E [×(k+1)]→L[ℝ] ℝ)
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
  have he (j : ℕ) : EqOn (F j) (G j) O := by
    induction j with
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

/-- Each horizontal derivative of the source at a boundary point is
the diagonal of a single rank-(k+1) tensor, independent of the velocity. -/
theorem tensor_source [FiniteDimensional ℝ E] (P : TensorPrimitive k u) (s : Sampler E k)
    (hg : Geodesic γ g) (cover : Covers γ O) (ho : IsOpen O)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) {x : E} (hx : x ∈ closure O) (n : ℕ) (e : E) :
    ∃ Q : E [×(k+1)]→L[ℝ] ℝ, ∀ v : Vel E,
      iteratedFDeriv ℝ n (fun z : E × E =>
        fderiv ℝ (P.normalize s).U z (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2))
        (x,v.val) (fun _ => (e,0)) = diag Q v.val := by
  let a : E → E [×k]→L[ℝ] ℝ := fun x => s.coeff (fun v => u (x,v))
  have ha : ContDiff ℝ ∞ a :=
    contDiff_iff_contDiffAt.mpr fun _ => s.smooth (w := u) fun v => (P.samples v).contDiffAt
  let D := fun z : E × E => fderiv ℝ (P.normalize s).U z
    (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2)
  have hD (z : E × E) (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ D z := by
    exact (((P.normalize s).smooth z hz).fderiv_right (m := ∞) (by simp)).clm_apply
      ((((hσ.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd)).prodMk
        ((((hΓ.contDiffAt.comp z contDiffAt_fst).clm_apply contDiffAt_snd).clm_apply contDiffAt_snd).neg))
  have diagD (y : E) (hy : y ∈ O) (v : Vel E) :
      D (y,v.val) = diag ((f - Covariant.nabla g a) y) v.val := by
    obtain ⟨q,t,ht,he⟩ := cover y hy v
    obtain ⟨hx,hv⟩ := hg q t ht
    have h₁ := (Ray.derivative hp hc q ht).sub (Covariant.chain hg ha q t ht)
    let z := fun r => ((γ.path q r).1,(γ.path q r).2.val)
    have hz : (fun r => u (γ.path q r)) - (fun r => Ray.eval a (γ.path q r)) =
        (P.normalize s).U ∘ z := funext fun r => ((P.normalize s).unit _ _).symm
    have hn : (z t).2 ≠ 0 :=
      norm_ne_zero_iff.mp ((γ.path q t).2.property.trans_ne one_ne_zero)
    have h₂ := (((P.normalize s).smooth (z t) hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hx.prodMk hv)
    change HasDerivAt ((fun r => u (γ.path q r)) - (fun r => Ray.eval a (γ.path q r))) _ t at h₁
    rw [hz] at h₁
    have h := h₂.unique h₁
    simp only [z,he,Ray.eval] at h
    exact h
  obtain ⟨s'⟩ := Projection.sampler (E := E) (k+1)
  let A := fun y => s'.coeff (fun v => D (y,v.val))
  have hA : ContDiff ℝ ∞ A := by
    refine contDiff_iff_contDiffAt.mpr fun y =>
      s'.smooth (w := fun p => D (p.1,p.2.val)) fun v => ?_
    have hn : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
    exact (hD (y,v.val) hn).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hd (y : E) (hy : y ∈ O) (v : Vel E) : D (y,v.val) = diag (A y) v.val := by
    have eq : (fun w : Vel E => D (y,w.val)) = traceMap E (k+1) ((f - Covariant.nabla g a) y) :=
      funext (diagD y hy)
    unfold A
    rw [eq,diagD y hy v]
    exact (congrFun (s'.fixes ((f - Covariant.nabla g a) y)) v).symm
  exact ⟨_,fun v => fixed_tensor_velocity hD hA ho hd n e v hx⟩

end
end OnePatch.Physical.Geometry.Contour.BoundaryJet
