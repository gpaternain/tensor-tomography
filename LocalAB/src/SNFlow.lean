import ConeBase

/-! The time and ray label maps suffice for a smooth local inverse.
The straightening equation implies both the ODE for its time slices
and the elapsed-time formula on the marked curve. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function Metric OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 6400

variable {E V H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {c : VelocityChart E V} {w : E × V → ℝ}
    {κ : E × V → H} {γ : ℝ → E × V} {t : ℝ}

private theorem flow_elapsed {time : E × V → ℝ} (T : FrameTransport c w)
    (hs : ∀ᶠ z in 𝓝 (γ t), ContDiffAt ℝ ∞ (fun z => (time z,κ z)) z)
    (hX : ∀ᶠ z in 𝓝 (γ t), fderiv ℝ (fun z => (time z,κ z)) z (T.X z) = (1,0))
    (hv : ∀ᶠ r in 𝓝 t, HasDerivAt γ (T.X (γ r)) r) :
    ∀ᶠ r in 𝓝 t, time (γ r) = time (γ t) + (r-t) := by
  have ht := hv.self_of_nhds.continuousAt.tendsto
  let f := time ∘ γ
  let g := fun r => time (γ t) + (r-t)
  have hd : ∀ᶠ r in 𝓝 t, HasDerivAt f 1 r := by
    filter_upwards [ht.eventually hs,ht.eventually hX,hv] with r h₁ h₂ h₃
    have d := (h₁.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h₃
    rw [h₂] at d
    exact d.fst
  have dg (r : ℝ) : HasDerivAt g 1 r := ((hasDerivAt_id' r).sub_const t).const_add _
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hd
  have eq : EqOn f g (ball t ε) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball t ε).isPreconnected
      (fun _ hr => (hsub hr).differentiableAt.differentiableWithinAt)
      (fun r _ => (dg r).differentiableAt.differentiableWithinAt)
      (fun r hr => (hsub hr).deriv.trans (dg r).deriv.symm)
      (mem_ball_self hε) (by simp [f,g])
  exact (eventually_mem_set.mpr (ball_mem_nhds t hε)).mono fun _ hr => eq hr

private theorem flow_inverse [CompleteSpace E] [CompleteSpace V]
    {F : E × V → ℝ × H} {p : E × V}
    (hs : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ F z)
    (hi : (fderiv ℝ F p).IsInvertible) :
    ∃ G : ℝ × H → E × V, (∀ᶠ z in 𝓝 p, G (F z) = z) ∧
      Tendsto G (𝓝 (F p)) (𝓝 p) ∧
      ∀ᶠ y in 𝓝 (F p), F (G y) = y ∧ ContDiffAt ℝ ∞ G y := by
  have hs' := hs.self_of_nhds
  have he : ∀ᶠ z in 𝓝 p, (fderiv ℝ F z).IsInvertible := by
    have ht : ContinuousAt (fun z => (fderiv ℝ F z).inverse) p :=
      (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp
        (hs'.fderiv_right (m := ∞) (by simp)).continuousAt
    have hn : (fderiv ℝ F p).inverse ≠ 0 := by
      obtain ⟨A,hA⟩ := hi
      rw [← hA,ContinuousLinearMap.inverse_equiv]
      intro hz
      have h : A.symm (1,0) = A.symm 0 := by
        change (A.symm : ℝ × H →L[ℝ] E × V) (1,0) = (A.symm : ℝ × H →L[ℝ] E × V) 0
        rw [hz]
        rfl
      exact one_ne_zero (congrArg Prod.fst (A.symm.injective h))
    filter_upwards [ht.eventually_ne hn] with z hz
    by_contra h
    exact hz (ContinuousLinearMap.inverse_of_not_isInvertible h)
  obtain ⟨A,hA⟩ := hi
  have hd : HasFDerivAt F (A : E × V →L[ℝ] ℝ × H) p := by
    rw [hA]
    exact (hs'.differentiableAt (by simp)).hasFDerivAt
  have h := hs'.hasStrictFDerivAt' hd (by simp)
  let G := h.localInverse F A p
  have ht : Tendsto G (𝓝 (F p)) (𝓝 p) := h.localInverse_tendsto
  refine ⟨G,h.eventually_left_inverse,ht,?_⟩
  filter_upwards [ht.eventually hs,ht.eventually he,h.eventually_right_inverse,
    ht.eventually h.eventually_left_inverse.eventually_nhds] with y hy hi' hr hl
  change F (G y) = y at hr
  refine ⟨hr,?_⟩
  obtain ⟨B,hB⟩ := hi'
  have hd' : HasFDerivAt F (B : E × V →L[ℝ] ℝ × H) (G y) := by
    rw [hB]
    exact (hy.differentiableAt (by simp)).hasFDerivAt
  have h₁ := hy.to_localInverse hd' (by simp)
  have h₂ := (hy.hasStrictFDerivAt' hd' (by simp)).localInverse_unique (g := G) hl
  rw [hr] at h₁ h₂
  exact h₁.congr_of_eventuallyEq h₂

theorem exists_flow_at [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (T : FrameTransport c w) (time : E × V → ℝ)
    (hs : ∀ᶠ z in 𝓝 (γ t), ContDiffAt ℝ ∞ (fun z => (time z,κ z)) z)
    (hi : (fderiv ℝ (fun z => (time z,κ z)) (γ t)).IsInvertible)
    (hX : ∀ᶠ z in 𝓝 (γ t), fderiv ℝ (fun z => (time z,κ z)) z (T.X z) = (1,0))
    (hv : ∀ᶠ r in 𝓝 t, HasDerivAt γ (T.X (γ r)) r) :
    ∃ C : FlowAt T κ γ t, C.time = time ∧
      ∀ᶠ y in 𝓝 (time (γ t),κ (γ t)), ContDiffAt ℝ ∞ C.lift y ∧
        (time (C.lift y),κ (C.lift y)) = y := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let F := fun z => (time z,κ z)
  obtain ⟨G,hl,ht,hr⟩ := flow_inverse hs hi
  have dh := hs.self_of_nhds.differentiableAt (by simp)
  have de := flow_elapsed T hs hX hv
  refine ⟨⟨⟨time,G,dh.fst,dh.snd,hr.self_of_nhds.2.differentiableAt (by simp),hl,
    hr.mono fun _ h => congrArg Prod.snd h.1⟩,?_,hr.mono fun _ h => h.2.continuousAt,de⟩,
    rfl,hr.mono fun _ h => h.symm⟩
  filter_upwards [hr,ht.eventually hs,ht.eventually hX,ht.eventually hl.eventually_nhds]
    with y hy hy' hx hg
  have dG := hy.2.differentiableAt (by simp)
  have dh' : DifferentiableAt ℝ G (F (G y)) := by
    rw [show F (G y) = y from hy.1]
    exact dG
  have h := differential_of_inverse (hy'.differentiableAt (by simp)) dh' hg (T.X (G y))
  rw [hx,hy.1] at h
  have d := dG.hasFDerivAt.comp_hasDerivAt y.1 ((hasDerivAt_id' y.1).prodMk
    (hasDerivAt_const y.1 y.2))
  rw [h] at d
  exact d

end
end OnePatch.Physical.Geometry.Contour
