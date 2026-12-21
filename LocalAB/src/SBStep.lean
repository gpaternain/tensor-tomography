import SBProjection
import SBTangent
import SBLinear
import SBJet
import SBSource

namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Metric Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry

open scoped ContDiff
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

namespace BoundaryJet
open OnePatch.Projection OnePatch.Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {O : Set E} {g : RankTwo.Frame E} {u : E × Vel E → ℝ}

/-- One induction step simultaneously treats all ambient directions.
The only component left after tangential differentiation is the pure
normal one, which polynomial division and the sampler eliminate. -/
theorem flat_step (P : SmoothPrimitive u) (s : Sampler E 1)
    (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (bd : Hypersurface O g) (n : ℕ)
    (ih : ∀ j, j ≤ n → ∀ x ∈ rim O, ∀ v : E, v ≠ 0 →
      iteratedFDeriv ℝ j (P.normalize s).U (x,v) = 0)
    (source_eq : ∀ x ∈ rim O, ∀ d : E, ∃ Q : RankTwo.Tensor E, ∀ v : Vel E,
      iteratedFDeriv ℝ n (fun z : E × E =>
        fderiv ℝ (P.normalize s).U z (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2))
        (x,v.val) (fun _ => (d,0)) = diag Q v.val)
    (x : E) (hx : x ∈ rim O) (w : E) (hw : w ≠ 0) :
    iteratedFDeriv ℝ (n+1) (P.normalize s).U (x,w) = 0 := by
  obtain ⟨l,e,b,he,hb,lift⟩ := bd x hx
  let d := g.σ x e
  let B := P.normalize s
  let X := fun z : E × E => (g.σ z.1 z.2,-g.Γ z.1 z.2 z.2)
  have hX : ContDiff ℝ ∞ X :=
    ((hσ.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      ((((hΓ.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd).neg)
  have hu (v : E) (hv : v ≠ 0) : ∀ᶠ z in 𝓝 (x,v), ContDiffAt ℝ ∞ B.U z := by
    filter_upwards [continuousAt_snd.eventually_ne hv] with z hz
    exact B.smooth _ hz
  have ht (v : E) (hv : v ≠ 0) (a : E × E) (ha : l a.1 = 0) :
      fderiv ℝ (iteratedFDeriv ℝ n B.U) (x,v) a = 0 := by
    have sm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ n B.U) (x,v) :=
      (B.smooth (x,v) hv).iteratedFDeriv_right (by norm_cast)
    exact tangent_zero hv l lift (sm.differentiableAt (by simp)) (ih n le_rfl) a ha
  let L := l.comp (g.σ x)
  let a : E × E := (d,0)
  let p := fun v : Vel E => iteratedFDeriv ℝ (n+1) B.U (x,v.val) (fun _ => a)
  have cp : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro v
    have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
    have sm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ (n+1) B.U) (x,v.val) :=
      (B.smooth (x,v.val) hv).iteratedFDeriv_right (by norm_cast)
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n+1) => E × E) ℝ (fun _ => a)
    exact ev.continuous.continuousAt.comp
      (sm.continuousAt.comp (f := fun w : Vel E => (x,w.val))
        (continuousAt_const.prodMk continuous_subtype_val.continuousAt))
  obtain ⟨Q,hQ⟩ := source_eq x hx d
  have eq (v : Vel E) : L v.val * p v = diag Q v.val := by
    have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (v.property.trans_ne one_ne_zero)
    have h := transport_jet (X := X) (hu v.val hv) (Filter.Eventually.of_forall
      (fun _ => hX.contDiffAt)) (n := n) (fun j hj => ih j hj x hx _ hv) (fun _ => a)
    have htan : l (X (x,v.val) - L v.val • a).1 = 0 := by
      change l (g.σ x v.val - l (g.σ x v.val) • g.σ x e) = 0
      simp [map_sub,map_smul,he]
    have h' := ht _ hv _ htan
    rw [map_sub,map_smul,sub_eq_zero] at h'
    rw [h'] at h
    exact (Eq.symm h).trans (hQ v)
  obtain ⟨A,hA⟩ := primitive_of_equation (l := L) (e := e) he b hb Q cp eq
  have hz : p = 0 := by
    have hk : s.proj p = 0 := projected P s x d (n+1)
    have hfix : s.proj p = p := by
      rw [hA]
      exact s.fixes A
    exact hfix.symm.trans hk
  refine normal_only (l.comp (ContinuousLinearMap.fst ℝ E E)) a he _
    (radial B x d (n+1) w hw (fun v => congrFun hz v)) ?_
  intro m i hi
  rw [jet_swap (hu w hw) m i,iteratedFDeriv_succ_apply_left]
  have heq : (m ∘ Equiv.swap 0 i) 0 = m i := by simp
  rw [heq,ht w hw _ hi]
  rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {Q : Type} {u : E × Vel E → ℝ} {f : E → RankTwo.Tensor E}
    {γ : Ray.Family E Q} {g : RankTwo.Frame E} {O : Set E}

/-- Zero ray integrals imply flatness of the sampled remainder along the
whole boundary in the base and velocity variables jointly. -/
theorem flat (P : SmoothPrimitive u) (s : Sampler E 1)
    (hg : Geodesic γ g) (cover : Covers γ O) (ho : IsOpen O)
    (hf : ContDiff ℝ ∞ f) (hσ : ContDiff ℝ ∞ g.σ) (hΓ : ContDiff ℝ ∞ g.Γ)
    (hc : ∀ q, Continuous (fun t => Ray.eval f (γ.path q t)))
    (hp : Ray.Primitive γ (Ray.eval f) u) (hz : ray γ (Ray.eval f) = 0)
    (bd : Hypersurface O g) (rim_bd : rim O ⊆ γ.bd) :
    ∀ j, ∀ x ∈ rim O, ∀ w : E, w ≠ 0 →
      iteratedFDeriv ℝ j (P.normalize s).U (x,w) = 0 := by
  have van := Ray.boundary hp P.continuous hz
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      intro x hx w hw
      have hb : (fun v => u (x,v)) = 0 := funext (van x (rim_bd hx))
      have hp₀ : ∀ v : Vel E, remainder s u (x,v) = 0 := by
        intro v
        change u (x,v) - s.proj (fun v => u (x,v)) v = 0
        rw [hb,van x (rim_bd hx)]
        have hproj : s.proj (0 : Vel E → ℝ) = 0 := by
          change traceMap E 1 (s.lift 0) = 0
          rw [map_zero,map_zero]
        rw [hproj]
        exact sub_zero _
      ext m
      have h0 := radial (P.normalize s) x 0 0 w hw (fun v => by
        rw [iteratedFDeriv_zero_apply,(P.normalize s).unit,hp₀])
      rw [iteratedFDeriv_zero_apply] at h0 ⊢
      exact h0
    | succ n =>
      exact flat_step P s hσ hΓ bd n (fun i hi => ih i (Nat.lt_succ_of_le hi))
        (fun _ hx => source P s hg cover ho hf hσ hΓ hc hp hx.1 n)

end BoundaryJet

end
end OnePatch.Physical.Geometry.Contour
