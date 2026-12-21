import KTrace
import JetLineRegular

/-! Inner circle, real slice and affine analyticity for arbitrary degree. -/
namespace OnePatch.Physical.Geometry.Contour
open Laurent Laurent.Circle Metric Topology Filter Set
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {T ρ r : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

def degreeContinued (l : ℕ) (L : (ℝ × V) →L[ℝ] Y) (W : Space V × Y → ℂ) (p : CSite V × ℂ) :=
  p.2^l * W (p.1.1,p.2⁻¹ • liftedSlope L p.1)

theorem Extension.degree_joint (l : ℕ) (g : Extension T ρ r F P L W) {x : CSite V} {z : ℂ}
    (hx : x ∈ ball 0 r) (hz : ‖z‖ = T/2) :
    ContDiffAt ℝ ∞ (degreeContinued l L W) (x,z) := by
  have sm : ContDiff ℝ ∞ (fun p : ℂ × Y => p.1 • p.2) :=
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Y →L[ℂ] Y).contDiff.comp
      contDiff_fst).clm_apply contDiff_snd).restrict_scalars ℝ
  have sl : ContDiff ℝ ∞ (liftedSlope L) :=
    (L.contDiff.comp (contDiff_const.prodMk contDiff_snd.fst)).add
      (sm.comp (contDiff_const.prodMk
        (L.contDiff.comp (contDiff_const.prodMk contDiff_snd.snd))))
  have hn : z ≠ 0 := norm_pos_iff.mp ((half_pos g.positive).trans_eq hz.symm)
  have hd : ContDiffAt ℝ ∞ (fun p : CSite V × ℂ => p.2⁻¹ • liftedSlope L p.1) (x,z) :=
    sm.contDiffAt.comp (x,z) (((show ContDiffAt ℝ ∞ Prod.snd (x,z)
      from contDiffAt_snd).inv hn).prodMk (sl.comp contDiff_fst).contDiffAt)
  obtain ⟨h₁,h₂⟩ := g.valid hx hz
  exact (contDiffAt_snd.pow l).mul ((g.smooth _ h₁ _ h₂).comp (x,z) (contDiffAt_fst.fst.prodMk hd))

variable [FiniteDimensional ℝ V]

theorem Extension.degree_inner (l : ℕ) (g : Extension T ρ r F P L W) :
    ∃ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued l L W (x,point (T/2) θ) := by
  haveI : ProperSpace (CSite V) := FiniteDimensional.proper ℝ _
  have hr := g.patch
  have ht := half_pos g.positive
  let b : ContDiffBump (0 : CSite V) := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let G (p : CSite V × ℂ) := b p.1 • degreeContinued l L W p
  have hz {x : CSite V} (hx : x ∉ closedBall 0 (3*r/4)) : b x = 0 :=
    b.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hx)).le
  have sub : closedBall (0 : CSite V) (3*r/4) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have sm (x : CSite V) (z : ℂ) (hz' : z ∈ sphere 0 (T/2)) : ContDiffAt ℝ ∞ G (x,z) := by
    by_cases hx : x ∈ closedBall 0 (3*r/4)
    · exact (b.contDiff.comp contDiff_fst).contDiffAt.smul
        (g.degree_joint l (sub hx) (mem_sphere_zero_iff_norm.mp hz'))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (x,z)).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds hx)] with y hy
    simp [G,hz hy]
  have hp (θ : ℝ) : point (T/2) θ ∈ sphere (0:ℂ) (T/2) :=
    mem_sphere_zero_iff_norm.mpr (point_norm ht θ)
  have hc : Continuous (point (T/2)) := by unfold point; fun_prop
  have hU (x : CSite V) : ∃ U : ℝ →ᵇ ℂ, ∀ θ, U θ = G (x,point (T/2) θ) := by
    have h : ContinuousOn (fun z => G (x,z)) (sphere 0 (T/2)) := by
      intro z h
      exact ((sm x z h).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    obtain ⟨M,hM⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn h
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
      (h.comp_continuous hc hp) M (fun θ => hM _ (hp θ)),fun _ => rfl⟩
  choose U h using hU
  refine ⟨U,smooth_family (isCompact_sphere _ _) hc hp U G sm h,?_,?_⟩
  · apply (isCompact_closedBall (0 : CSite V) (3*r/4)).of_isClosed_subset (isClosed_tsupport U)
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    apply Classical.byContradiction
    intro hn
    apply hx
    ext θ
    simp [h,G,hz hn]
  intro x hx θ
  have he : b x = 1 := (b.eventuallyEq_one_of_mem_ball hx).eq_of_nhds
  simp [h,G,he]

end

open Laurent Laurent.Circle Metric Topology Filter Set Recenter Boxes Concrete MeasureTheory
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
  {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
  {H : Site V → ℂ → ℂ}

variable [MeasurableSpace V]

/-- Buffer the complex test while retaining the exact real slice required
by the jet identities. The input can use the inner circle. -/
theorem DegreeSlopeData.real_slice {l : ℕ} (g : DegreeSlopeData l T ρ r F P H)
    (μ : Measure (Phase V)) (ha : a ≤ 1/100) (hc : 0 < c) (hc' : c ≤ 1/100)
    (h : 2*a < (r/4)^2) (i : Index V a)
    (f : Phase V → ℂ) (hf : ∀ x ∈ omega V c c 8, ContDiffAt ℝ ∞ f x)
    (he : ∀ x ∈ Q V (6*c), f (x,0) =
      complexIntegral (T/2) (degreeUncut l (half_pos g.positive) P (spatial (place a i.val x)))
        (place a i.val x).2.2.2.2) :
    ∃ k : Test μ (omega V c c 8),
      Restriction k.val T (degreeUncut l g.positive P) i c ∧
      ∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] f := by
  obtain ⟨k,hk⟩ := buffered_test μ hc f hf
  refine ⟨k,?_,hk⟩
  intro x hx
  have h₇ : (x,(0 : V)) ∈ closedOmega V c c 7 :=
    ⟨(mem_ball.mp hx).le.trans (by linarith),mem_closedBall_self (by positivity)⟩
  have ht := g.positive
  have hr := g.patch
  have hs : spatial (place a i.val x) ∈ ball (0 : Site V) r :=
    ball_subset_ball (by linarith) (placed_small ha hc' (by positivity) h i hx)
  rw [(hk _ h₇).eq_of_nhds,he x hx]
  exact (change_radius (half_pos ht) ht (l+1) _ _ (g.radius hs (by linarith))
    (g.radius hs (by linarith)) _).symm

end

open Recenter Boxes Topology Laurent.Circle Concrete Filter Set Metric MeasureTheory
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}

variable [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- One trace, uniform in all centres. Each test has the prescribed
restriction and agrees with the actual unbuffered contour on a neighbourhood
of every point of the closed seven-box. -/
theorem Extension.degree_tests (l : ℕ) (g : Extension T ρ r F P L W) :
    ∃ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued l L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)),
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (degreeUncut l g.positive P) i c ∧
          ∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i := by
  obtain ⟨U,hu,hk,he⟩ := g.degree_inner l
  refine ⟨U,hu,hk,he,?_⟩
  intro a c ha hc hc' h i μ
  have ht := g.positive
  have hr := g.patch
  have hc₂ : c ≤ 1/100 := by linarith
  apply (g.degreeExterior l).real_slice μ ha hc hc₂ h i (unbuffered T U i)
    (fun _ _ => (unbuffered_smooth ht hu i).contDiffAt)
  intro x hx
  let y := spatial (place a i.val x)
  have hy : y ∈ ball 0 (r/4) := placed_small ha hc₂ (by positivity) h i hx
  have hy' : (y.1,y.2,(0 : V)) ∈ ball (0 : CSite V) (r/2) := by
    have h' : y ∈ ball 0 (r/2) := ball_subset_ball (by linarith) hy
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero] at h' ⊢
    exact ⟨h'.1,h'.2,by positivity⟩
  have hv : U (complexPlace i (x,0)) = degreeUncut l (half_pos ht) P y := by
    rw [show complexPlace i (x,0) = (y.1,y.2,0) by simp [complexPlace,y]]
    ext θ
    rw [he _ hy',(g.degreeExterior l).values (ball_subset_ball (by linarith) hy)
      (show T/4 < T/2 by linarith) θ]
    simp [degreeContinued,liftedSlope,degreeExteriorValue]
  unfold unbuffered
  rw [hv]

end

open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff ENat
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


theorem Extension.degree_affine_eval {l : ℕ} (g : Extension T ρ r F P L W)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued l L W (x,point (T/2) θ))
    {q : CSite V} {u : V} {z : ℂ} (hi : affineSlope q u z ∈ ball 0 (r/2)) (θ : ℝ) :
    DifferentiableAt ℂ (fun w => U (affineSlope q u w) θ) z := by
  let S := {t | affineSlope q u t ∈ ball 0 (r/2)}
  have ho : IsOpen S := isOpen_ball.preimage ((affineSlope_joint u).continuous.comp
    (continuous_const.prodMk continuous_id))
  have hp := affine_lines (D := S) (r := r) L (fun _ : Unit => q) u continuous_const
    (fun _ hw _ => hw)
  let v := point (T/2) θ
  have hs := g.valid (ball_subset_ball (half_lt_self g.patch).le hi)
    (point_norm (half_pos g.positive) θ)
  have hw : DifferentiableAt ℂ (fun y => W (q.1,y)) (v⁻¹ • liftedSlope L (affineSlope q u z)) :=
    g.holo _ hs.1 _ hs.2
  have dv : DifferentiableAt ℂ (fun w => v⁻¹ • liftedSlope L (affineSlope q u w)) z :=
    (hp.vertical z hi ()).const_smul v⁻¹
  have e : (fun w => U (affineSlope q u w) θ) =ᶠ[𝓝 z]
      (fun w => v^l * W (q.1, v⁻¹ • liftedSlope L (affineSlope q u w))) := by
    filter_upwards [ho.mem_nhds hi] with w hw'
    rw [he _ hw']
    rfl
  have dd := hw.comp z dv
  exact (dd.const_mul (v^l)).congr_of_eventuallyEq e

theorem Extension.degree_jet_eval {l : ℕ} (g : Extension T ρ r F P L W) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued l L W (x,point (T/2) θ))
    (v : CSite V) {q : CSite V} {u : V} {z : ℂ}
    (hi : affineSlope q u z ∈ ball 0 (r/2)) (θ : ℝ) :
    DifferentiableAt ℂ (fun w => jetTrace U v (affineSlope q u w) θ) z := by
  let H := fun (x : CSite V) (w : ℂ) => U (affineSlope x u w) θ
  let E := BoundedContinuousFunction.evalCLM (β := ℂ) ℝ θ
  have hH : ContDiff ℝ ∞ (Function.uncurry H) :=
    E.contDiff.comp (hu.comp (affineSlope_joint u))
  obtain ⟨O,S,ho,hq,hs,hz,hsub⟩ := mem_nhds_prod_iff'.mp
    ((isOpen_ball.preimage (affineSlope_joint u).continuous).mem_nhds
      (show (q,z) ∈ (fun p : CSite V × ℂ => affineSlope p.1 u p.2) ⁻¹' ball 0 (r/2) from hi))
  have h := horizontal_holomorphic (H := H) ho hs
    (fun _ _ _ _ => hH.contDiffAt.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)))
    (fun x hx w hw => g.degree_affine_eval he (hsub (show (x,w) ∈ O ×ˢ S from ⟨hx,hw⟩)) θ)
    hq v hz
  apply h.congr_of_eventuallyEq
  filter_upwards with w
  let d : CSite V := (0,w.re • u,w.im • u)
  have e : (fun x => H x w) = E ∘ U ∘ (fun x => id x + d) := by
    funext x
    have hq' : affineSlope x u w = x + d := Prod.ext (by simp [affineSlope,d]) (Prod.ext rfl rfl)
    unfold H
    rw [hq']
    rfl
  have hd := E.hasFDerivAt.comp q
    ((hu.differentiable (by simp) _).hasFDerivAt.comp q ((hasFDerivAt_id q).add_const d))
  rw [e,hd.fderiv]
  have hq' : affineSlope q u w = q + d := Prod.ext (by simp [affineSlope,d]) (Prod.ext rfl rfl)
  rw [hq']
  rfl

end

open Recenter Boxes Topology Laurent Laurent.Circle Concrete Filter Set Metric MeasureTheory Reflected
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V Y X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace X] {D : Set ℂ}
    {T ρ r a c : ℝ} {F : Space V → ℝ × V → ℂ}
    {P : Space V → FormalMultilinearSeries ℝ (ℝ × V) ℂ}
    {L : (ℝ × V) →L[ℝ] Y} {W : Space V × Y → ℂ}
    {U : CSite V → ℝ →ᵇ ℂ}


theorem Extension.degree_affine_analytic {l : ℕ} (g : Extension T ρ r F P L W) (hu : ContDiff ℝ ∞ U)
    (he : ∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = degreeContinued l L W (x,point (T/2) θ)) :
    AffineAnalytic r U ∧ ∀ v : CSite V, AffineAnalytic r (jetTrace U v) := by
  exact ⟨⟨hu,fun _ _ _ hi => g.degree_affine_eval he hi⟩,
    fun v => ⟨jetTrace_smooth hu v,fun _ _ _ hi => g.degree_jet_eval hu he v hi⟩⟩


end
end OnePatch.Physical.Geometry.Contour
