import SChoice
import STQuadratic
import STDecomp
import FlowEvolution

/-!
# Projective transport in a variable number of slopes

Take an adapted chart with coordinates (s,y,z). Its longitudinal axis y
becomes the time coordinate. The slope space has one component for s
and one for every z component. The identification with Euclidean slopes
preserves vector space structure. No orthogonality of the original
coordinates is needed.

All cutoffs and coefficient families in the local spray are chosen
before choosing a scale. Time-zero labels and the two regular end
regions can be chosen afterwards.
-/
namespace OnePatch.Physical.Geometry.Contour.SprayPatchND
open Set Filter Topology Metric Function Module Real
open OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry OnePatch.Midpoint
open OnePatch.Angular.Calculus.Realization
open SprayPatch (dir turn field speed pde affine)
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

abbrev SlopeSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem plane_identification (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] :
    Nonempty ((ℝ × Z) ≃L[ℝ] SlopeSpace (1 + Module.finrank ℝ Z)) :=
  ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,SlopeSpace])⟩

variable {n : ℕ} {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def slopeChart (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) : (ℝ × Z) ≃L[ℝ] (Fin n → ℝ) :=
  (J.trans (EuclideanSpace.basisFun (Fin n) ℝ).repr.toContinuousLinearEquiv).trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))

theorem slopeChart_eq (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (y : ℝ × Z) :
    slopeFrame (EuclideanSpace.basisFun (Fin n) ℝ) (slopeChart J y) = J y :=
  (EuclideanSpace.basisFun (Fin n) ℝ).repr.symm_apply_apply (J y)

/-- Change the distinguished axis, then identify the transverse coordinates. -/
def K (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) : Space Z ≃L[ℝ] ℝ × SlopeSpace n :=
  (ContactChart.reorder Z).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prod J)

/-- Base points scale with the parameter. Projective slopes stay unscaled. -/
def scale (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (ε : ℝ) :
    ((ℝ × SlopeSpace n) × SlopeSpace n) →L[ℝ] (Space Z × (ℝ × Z)) :=
  (ε • (K J).symm.toContinuousLinearMap).prodMap J.symm.toContinuousLinearMap

section
variable (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (ε : ℝ)

def unscale : (Space Z × (ℝ × Z)) →L[ℝ] ((ℝ × SlopeSpace n) × SlopeSpace n) :=
  (ε⁻¹ • (K J).toContinuousLinearMap).prodMap J.toContinuousLinearMap

theorem scale_back (he : ε ≠ 0) (z : Space Z × (ℝ × Z)) :
    scale J ε (unscale J ε z) = z := by
  change (ε • (K J).symm (ε⁻¹ • K J z.1), J.symm (J z.2)) = z
  rw [map_smul, ContinuousLinearEquiv.symm_apply_apply, smul_inv_smul₀ he,
      ContinuousLinearEquiv.symm_apply_apply]

theorem unscale_back (he : ε ≠ 0) (z : (ℝ × SlopeSpace n) × SlopeSpace n) :
    unscale J ε (scale J ε z) = z := by
  change (ε⁻¹ • K J (ε • (K J).symm z.1), J (J.symm z.2)) = z
  rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, inv_smul_smul₀ he,
      ContinuousLinearEquiv.apply_symm_apply]

/-- Pull the marked path back into the scaled flow, retaining both regular ends. -/
theorem scaled_path {ι : Type} {R : LocalSpray (SlopeSpace n) ι} {A : Acceleration Z}
    {γ : ℝ → Space Z × (ℝ × Z)} {O : Set (Space Z × (ℝ × Z))}
    (he : ε ≠ 0)
    (hc : γ 0 = 0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt γ (field A (γ t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → γ t ∈ O)
    (hf : ∀ᶠ z in 𝓝 0, scale J ε (R.field ε z) = ε • field A (scale J ε z)) :
    ∃ c : ℝ → (ℝ × SlopeSpace n) × SlopeSpace n, c 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, HasDerivAt c (R.field ε (c t)) t) ∧
      ∀ᶠ t in 𝓝 0, t ≠ 0 → c t ∈ scale J ε ⁻¹' O := by
  let d := fun t : ℝ => ε * t
  let c := unscale J ε ∘ γ ∘ d
  have hd (t : ℝ) : HasDerivAt d ε t := by
    simpa [d] using (hasDerivAt_id' t).const_mul ε
  have h0 : c 0 = 0 := by simp [c,d,hc]
  have ht : Tendsto d (𝓝 0) (𝓝 0) := by
    simpa [d] using (hd 0).continuousAt.tendsto
  have hγ : Tendsto γ (𝓝 0) (𝓝 0) := by
    simpa only [hc] using ode.self_of_nhds.continuousAt.tendsto
  have hU : Tendsto (unscale J ε) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (unscale J ε).continuous.tendsto 0
  have ht' : Tendsto c (𝓝 0) (𝓝 0) := hU.comp (hγ.comp ht)
  have hc' (t : ℝ) : scale J ε (c t) = γ (d t) := scale_back J ε he _
  refine ⟨c,h0,?_,?_⟩
  · filter_upwards [ht.eventually ode,ht'.eventually hf] with t h h'
    rw [hc'] at h'
    have hd' := (unscale J ε).hasFDerivAt.comp_hasDerivAt t (h.scomp t (hd t))
    rw [← h', unscale_back J ε he] at hd'
    exact hd'
  · filter_upwards [ht.eventually reg] with t h hn
    rw [mem_preimage,hc']
    exact h (mul_ne_zero he hn)

end

/-! The real change of variables preserves the affine end data and the
quadratic source of the projective equation. -/
section
variable {F : Space Z → ℝ × Z → ℂ} {A : Acceleration Z}
    {f : Space Z → Space Z →L[ℝ] Space Z →L[ℝ] ℂ}
    {ι : Type} {R : LocalSpray (SlopeSpace n) ι}
    {ε : ℝ} {z : (ℝ × SlopeSpace n) × SlopeSpace n}

theorem scaled_affine (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (h : affine F (scale J ε z)) :
    QuadraticSlope (curry (uncurry F ∘ scale J ε)) z.1 z.2 := by
  obtain ⟨L,hL⟩ := h
  let T := (0 : SlopeSpace n →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  refine linear_slope (1,0) T L ?_
  filter_upwards [(J.symm.continuous.tendsto z.2).eventually hL] with q hq
  have he : (1,0) + T q = ((1:ℝ), J.symm q) := by simp [T]
  rw [he]
  exact hq

private theorem split_drift {u : (ℝ × SlopeSpace n) × SlopeSpace n → ℂ}
    (hu : DifferentiableAt ℝ u z) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε) (curry u) z.1 z.2 =
    fderiv ℝ u z (R.field ε z) + (R.lower ε z.1 z.2 : ℂ) * u z := by
  obtain ⟨y,q⟩ := z
  have hd := hu.hasFDerivAt
  have hy := hd.comp (f := fun t : ℝ × SlopeSpace n => (t,q)) y
    ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const q y))
  have hq := hd.comp (f := fun t : SlopeSpace n => (y,t)) q
    ((hasFDerivAt_const (𝕜 := ℝ) y q).prodMk (hasFDerivAt_id q))
  have e : R.field ε (y,q) = ((1,q),0) + ((0 : ℝ × SlopeSpace n),R.g ε y q) := by
    simp [LocalSpray.field]
  rw [driftSource,Complex.ofReal_one,one_mul,← add_assoc,e,map_add]
  change fderiv ℝ (u ∘ (fun t : ℝ × SlopeSpace n => (t,q))) y (1,q) +
    fderiv ℝ (u ∘ (fun t : SlopeSpace n => (y,t))) q (R.g ε y q) + _ = _
  rw [hy.fderiv,hq.fderiv]
  rfl

private theorem scaled_pde (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n))
    (he : scale J ε (R.field ε z) = ε • field A (scale J ε z))
    (hl : R.lower ε z.1 z.2 = ε * speed A (scale J ε z))
    (hd : ContDiffAt ℝ ∞ (uncurry F) (scale J ε z)) (hp : pde A F f (scale J ε z)) :
    driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε)) z.1 z.2 =
    ε • f (scale J ε z).1 (dir (scale J ε z).2) (dir (scale J ε z).2) := by
  have hF := hd.differentiableAt (by simp)
  have hs := (scale J ε).differentiableAt (x := z)
  unfold pde at hp
  rw [split_drift (hF.comp z hs),fderiv_comp z hF hs,(scale J ε).fderiv,
    ContinuousLinearMap.comp_apply,he,hl,map_smul,← hp,smul_add,Complex.ofReal_mul,mul_assoc]
  rfl

theorem scaled_source (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n))
    (h : ∀ᶠ w in 𝓝 z,
      scale J ε (R.field ε w) = ε • field A (scale J ε w) ∧
      R.lower ε w.1 w.2 = ε * speed A (scale J ε w) ∧
      ContDiffAt ℝ ∞ (uncurry F) (scale J ε w) ∧ pde A F f (scale J ε w)) :
    QuadraticSlope (driftSource (fun _ _ => 1) (R.g ε) (R.lower ε)
      (curry (uncurry F ∘ scale J ε))) z.1 z.2 := by
  let T := (0 : SlopeSpace n →L[ℝ] ℝ).prod J.symm.toContinuousLinearMap
  let L := (ContactChart.reorder Z).symm.toContinuousLinearMap.comp T
  refine bilinear_slope (0,1,0) L (ε • f (scale J ε z).1) ?_
  have ht : Tendsto (fun q : SlopeSpace n => (z.1,q)) (𝓝 z.2) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).tendsto z.2
  filter_upwards [ht.eventually h] with q hq
  obtain ⟨he,hl,hd,hp⟩ := hq
  have ei : (0,1,0) + L q = dir (J.symm q) := by
    change ((0,1,0) : Space Z) + ((J.symm q).1,0,(J.symm q).2) = _
    simp [dir]
  rw [ei]
  exact scaled_pde J he hl hd hp

end

/-! A single compact coefficient family for all sufficiently small scales. -/
section
open ProjectiveTerms

theorem local_spray_exists
    (A : (ℝ × SlopeSpace n) → (ℝ × SlopeSpace n) →L[ℝ] (ℝ × SlopeSpace n) →L[ℝ] (ℝ × SlopeSpace n))
    (hs : ContDiff ℝ ∞ A) :
    ∃ (ι : Type) (R : LocalSpray (SlopeSpace n) ι),
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ z in 𝓝 (0 : (ℝ × SlopeSpace n) × SlopeSpace n), R.χ z.1 z.2 = 1) ∧
      ∀ᶠ z : ℝ × ((ℝ × SlopeSpace n) × SlopeSpace n) in 𝓝 0,
        let a := A (z.1 • z.2.1) (1,z.2.2) (1,z.2.2)
        R.g z.1 z.2.1 z.2.2 = z.1 • (a.2 - a.1 • z.2.2) ∧
        R.lower z.1 z.2.1 z.2.2 = z.1 * a.1 := by
  let β : ContDiffBump (0 : ℝ × (ℝ × SlopeSpace n)) :=
    ⟨1/16,1/8,by norm_num,by norm_num⟩
  let χ : ContDiffBump (0 : ℝ × SlopeSpace n) :=
    ⟨1/16,1/8,by norm_num,by norm_num⟩
  let f := fun (i : Term (SlopeSpace n)) (z : ℝ × (ℝ × SlopeSpace n)) =>
    extract i.2.2 (A (z.1 • z.2) (axis i.1) (axis i.2.1))
  have hf (i : Term (SlopeSpace n)) : ContDiff ℝ ∞ (f i) :=
    (extract i.2.2).contDiff.comp
      (((hs.comp (contDiff_fst.smul contDiff_snd)).clm_apply contDiff_const).clm_apply
        contDiff_const)
  let R : LocalSpray (SlopeSpace n) (Term (SlopeSpace n)) := {
    terms := Finset.univ
    shape := fun i => shape i.1 i.2.1 i.2.2
    tail := fun i => ProjectiveTerms.tail i.2.2
    a := fun i ε y => β (ε,y) * f i (ε,y)
    cut := χ
    smooth := fun i => β.contDiff.mul (hf i)
    compact := fun i => β.hasCompactSupport.mul_right (f' := f i)
    collar := by
      intro i ε
      refine ⟨1/8,by norm_num,?_⟩
      intro y hy
      have h : β.rOut ≤ dist (ε,y) 0 := by
        rw [dist_zero_right]
        exact (le_of_lt hy).trans ((norm_fst_le y).trans (norm_snd_le (ε,y)))
      rw [β.zero_of_le_dist h,zero_mul]
    smoothCut := χ.contDiff
    compactCut := χ.hasCompactSupport
    collarCut := by
      refine ⟨1/8,by norm_num,?_⟩
      intro t ht q
      apply χ.zero_of_le_dist
      rw [dist_zero_right]
      exact (le_of_lt ht).trans (norm_fst_le (t,q)) }
  refine ⟨_,R,fun _ _ => ⟨χ.nonneg,χ.le_one⟩,?_,?_⟩
  · have h : Continuous (fun z : (ℝ × SlopeSpace n) × SlopeSpace n => (z.1.1,z.2)) :=
      continuous_fst.fst.prodMk continuous_snd
    exact (h.tendsto 0).eventually χ.eventuallyEq_one
  · have h : Continuous (fun z : ℝ × ((ℝ × SlopeSpace n) × SlopeSpace n) => (z.1,z.2.1)) :=
      continuous_fst.prodMk continuous_snd.fst
    filter_upwards [(h.tendsto 0).eventually β.eventuallyEq_one] with z hz
    change β (z.1,z.2.1) = 1 at hz
    have e := sum_terms (A (z.1 • z.2.1)) z.2.2 z.1
    constructor
    · simpa [LocalSpray.g, R, f, hz, Prod.snd_sum,project_apply] using congrArg Prod.snd e
    · simpa [LocalSpray.lower, R, f, hz, Prod.fst_sum,project_apply] using congrArg Prod.fst e

end

private def pushAccel (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (A : Acceleration Z) (x : ℝ × SlopeSpace n) :
    (ℝ × SlopeSpace n) →L[ℝ] (ℝ × SlopeSpace n) →L[ℝ] (ℝ × SlopeSpace n) :=
  let P := (K J).toContinuousLinearMap
  let B := (K J).symm.toContinuousLinearMap
  let C := ContinuousLinearMap.compL ℝ (Space Z) (Space Z) (ℝ × SlopeSpace n) P
  let D := (ContinuousLinearMap.compL ℝ (ℝ × SlopeSpace n) (Space Z) (ℝ × SlopeSpace n)).flip B
  D.comp ((C.comp (A (B x))).comp B)

private theorem push_smooth (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (A : Acceleration Z)
    (hs : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (pushAccel J A) := by
  unfold pushAccel
  exact contDiff_const.clm_comp
    ((contDiff_const.clm_comp (hs.comp (K J).symm.contDiff)).clm_comp contDiff_const)

private theorem push_diag (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (A : Acceleration Z)
    (ε : ℝ) (z : (ℝ × SlopeSpace n) × SlopeSpace n) :
    pushAccel J A (ε • z.1) (1,z.2) (1,z.2) =
      K J (A (scale J ε z).1 (dir (scale J ε z).2) (dir (scale J ε z).2)) := by
  change K J (A ((K J).symm (ε • z.1)) ((K J).symm (1,z.2)) ((K J).symm (1,z.2))) = _
  rw [map_smul]
  rfl

theorem scaled_spray_exists (J : (ℝ × Z) ≃L[ℝ] (SlopeSpace n)) (A : Acceleration Z)
    (hs : ContDiff ℝ ∞ A) :
    ∃ (ι : Type) (R : LocalSpray (SlopeSpace n) ι),
      (∀ y q, R.χ y q ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ᶠ z : ℝ × ((ℝ × SlopeSpace n) × SlopeSpace n) in 𝓝 0,
        R.χ z.2.1 z.2.2 = 1 ∧
        scale J z.1 (R.field z.1 z.2) = z.1 • field A (scale J z.1 z.2) ∧
        R.lower z.1 z.2.1 z.2.2 = z.1 * speed A (scale J z.1 z.2) := by
  obtain ⟨ι,R,hχ,h1,hg⟩ := local_spray_exists (pushAccel J A) (push_smooth J A hs)
  refine ⟨ι,R,hχ,?_⟩
  have ht : Tendsto Prod.snd (𝓝 (0 : ℝ × ((ℝ × SlopeSpace n) × SlopeSpace n))) (𝓝 0) :=
    continuous_snd.tendsto 0
  filter_upwards [ht.eventually h1,hg] with z hz he
  dsimp only at he
  rw [push_diag J A z.1 z.2] at he
  refine ⟨hz, Prod.ext rfl ?_, he.2⟩
  let a := A (scale J z.1 z.2).1 (dir (scale J z.1 z.2).2) (dir (scale J z.1 z.2).2)
  change J.symm (R.g z.1 z.2.1 z.2.2) = z.1 • ((a.1,a.2.2) - a.2.1 • J.symm z.2.2)
  rw [he.1]
  change J.symm (z.1 • (J (a.1,a.2.2) - a.2.1 • z.2.2)) = _
  rw [map_smul,map_sub,map_smul,J.symm_apply_apply]

/-! Time-zero labels and regular patches near both ends. -/
/-- The time-zero data identify points at each fixed time.  Only the
invariance of the data is local, as the cutoff need not match the original
field away from the chart centre. -/
theorem local_spray_label {ι : Type} (R : LocalSpray (SlopeSpace n) ι) (ε : ℝ)
    (ivp : SmoothIVP ((SlopeSpace n) × SlopeSpace n)) :
    ∃ L : ((ℝ × SlopeSpace n) × SlopeSpace n) → (SlopeSpace n) × SlopeSpace n, ContDiff ℝ ∞ L ∧ L 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, fderiv ℝ L z (R.field ε z) = 0) ∧
      ∀ z w, z.1.1 = w.1.1 → L z = L w → z = w := by
  let H := fun z : ℝ × ((SlopeSpace n) × SlopeSpace n) => (z.2.2, R.g ε (z.1,z.2.1) z.2.2)
  have hH : ContDiff ℝ ∞ H := by
    refine contDiff_snd.snd.prodMk ?_
    unfold LocalSpray.g
    refine ContDiff.sum fun i _ => ?_
    exact ((contDiff_const.mul ((R.smooth i).comp
      (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd.fst)))).mul
        ((R.shape i).smooth.comp contDiff_snd.snd)).smul contDiff_const
  let ψ : ContDiffBump (0 : ℝ × ((SlopeSpace n) × SlopeSpace n)) := ⟨1,2,by norm_num,by norm_num⟩
  let G := fun z => ψ z • H z
  have hG : ContDiff ℝ ∞ G := ψ.contDiff.smul hH
  have hk : HasCompactSupport G := ψ.hasCompactSupport.smul_right
  obtain ⟨Φ,hΦ,he,hd⟩ := ivp G hG hk
  have hi := ivp_inversion hG hk he hd
  let L := fun z : (ℝ × SlopeSpace n) × SlopeSpace n => Φ (z.1.1,0,z.1.2,z.2)
  have hl : ContDiff ℝ ∞ L :=
    hΦ.comp (contDiff_fst.fst.prodMk (contDiff_const.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))
  let P := fun (s : ℝ) (a : SlopeSpace n × SlopeSpace n) => ((s,(Φ (0,s,a)).1),(Φ (0,s,a)).2)
  have hpl (z : (ℝ × SlopeSpace n) × SlopeSpace n) : P z.1.1 (L z) = z := by
    dsimp only [P,L]
    rw [hi]
  have hlp (s : ℝ) (a : SlopeSpace n × SlopeSpace n) : L (P s a) = a := hi 0 s a
  refine ⟨L,hl,he 0 0,?_,?_⟩
  · have hp : Continuous (fun z : (ℝ × SlopeSpace n) × SlopeSpace n => (z.1.1,z.1.2,z.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
    filter_upwards [(hp.tendsto 0).eventually ψ.eventuallyEq_one] with z hz
    have h' := hd 0 (L z) z.1.1
    have ht : Φ (0,z.1.1,L z) = (z.1.2,z.2) := hi z.1.1 0 _
    rw [ht] at h'
    change HasDerivAt _ (ψ (z.1.1,z.1.2,z.2) • H (z.1.1,z.1.2,z.2)) _ at h'
    change ψ (z.1.1,z.1.2,z.2) = 1 at hz
    rw [hz,one_smul] at h'
    have h₁ := (ContinuousLinearMap.fst ℝ (SlopeSpace n) (SlopeSpace n)).hasFDerivAt.comp_hasDerivAt z.1.1 h'
    have h₂ := (ContinuousLinearMap.snd ℝ (SlopeSpace n) (SlopeSpace n)).hasFDerivAt.comp_hasDerivAt z.1.1 h'
    have hP : HasDerivAt (fun t => P t (L z)) (R.field ε z) z.1.1 :=
      ((hasDerivAt_id' z.1.1).prodMk h₁).prodMk h₂
    have hx := ((hl.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq z.1.1 hP (hpl z).symm)
    have hy : HasDerivAt (L ∘ fun t => P t (L z)) 0 z.1.1 := by
      apply (hasDerivAt_const z.1.1 (L z)).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => hlp t (L z)
    exact hx.unique hy
  · intro z w ht heq
    exact (hpl z).symm.trans ((congrArg₂ P ht heq).trans (hpl w))

private theorem local_value {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} (hd : ∀ᶠ t in 𝓝 0, HasDerivAt f 0 t) : ∀ᶠ t in 𝓝 0, f t = f 0 := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℝ) r).isPreconnected
    (f := f) (fun _ hx => (show HasDerivAt f 0 _ from h hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (show HasDerivAt f 0 _ from h hx).deriv) ht (mem_ball_self hr)

/-- A punctured regular trajectory gives a tube inside an arbitrary
neighbourhood.  Its two end bands may be taken arbitrarily close to zero. -/
theorem small_label_box {ι : Type} (R : LocalSpray (SlopeSpace n) ι) (ε : ℝ)
    (ivp : SmoothIVP ((SlopeSpace n) × SlopeSpace n))
    (D0 : Set ((ℝ × SlopeSpace n) × SlopeSpace n)) (hd : D0 ∈ 𝓝 0)
    (O0 : Set ((ℝ × SlopeSpace n) × SlopeSpace n)) (ho : IsOpen O0)
    (c : ℝ → ((ℝ × SlopeSpace n) × SlopeSpace n)) (hc : c 0 = 0)
    (ode : ∀ᶠ t in 𝓝 0, HasDerivAt c (R.field ε (c t)) t)
    (reg : ∀ᶠ t in 𝓝 0, t ≠ 0 → c t ∈ O0) :
    ∃ D O L s t, LabelBox R ε D O L s t ∧ D ⊆ D0 ∧ O ⊆ O0 ∧
      (∃ d : ℝ, d < 1/4 ∧ ∀ z ∈ D, |z.1.1| ≤ d) := by
  obtain ⟨L,hL,hL0,hInv,hInj⟩ := local_spray_label R ε ivp
  have ht : Tendsto c (𝓝 0) (𝓝 0) := by
    simpa only [hc] using ode.self_of_nhds.continuousAt.tendsto
  let ℓ := (ContinuousLinearMap.fst ℝ ℝ (SlopeSpace n)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × SlopeSpace n) (SlopeSpace n))
  have ht0 : ∀ᶠ t in 𝓝 0, HasDerivAt (fun u => ℓ (c u) - u) 0 t := by
    filter_upwards [ode] with t hd
    have hp : HasDerivAt (ℓ ∘ c) (1:ℝ) t := ℓ.hasFDerivAt.comp_hasDerivAt t hd
    simpa only [sub_self,Function.comp_def] using hp.sub (hasDerivAt_id' t)
  have htime : ∀ᶠ t in 𝓝 0, (c t).1.1 = t := by
    filter_upwards [local_value ht0] with t he
    rw [hc,map_zero,sub_zero,sub_eq_zero] at he
    exact he
  have hl0 : ∀ᶠ t in 𝓝 0, HasDerivAt (L ∘ c) 0 t := by
    filter_upwards [ode,ht.eventually hInv] with t hd hh
    exact hh ▸ (hL.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hd
  have hlabel : ∀ᶠ t in 𝓝 0, L (c t) = 0 := by
    filter_upwards [local_value hl0] with t he
    simpa only [Function.comp_apply,hc,hL0] using he
  have hsmall : ∀ᶠ z : (ℝ × SlopeSpace n) × SlopeSpace n in 𝓝 0, |z.1.1| < 1/8 :=
    (isOpen_lt continuous_fst.fst.abs continuous_const).mem_nhds (by norm_num)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hd (inter_mem hInv hsmall))
  let D := ball (0 : (ℝ × SlopeSpace n) × SlopeSpace n) r
  have hcD : ∀ᶠ t in 𝓝 0, c t ∈ D := ht (ball_mem_nhds _ hr)
  have H : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z : (ℝ × SlopeSpace n) × SlopeSpace n, z.1.1 = t →
      L z = 0 → z ∈ D ∧ (t ≠ 0 → z ∈ O0) := by
    filter_upwards [hcD,htime,hlabel,reg] with t hx h1 h2 h3
    intro z hz h0
    rw [hInj z (c t) (hz.trans h1.symm) (h0.trans h2.symm)]
    exact ⟨hx,h3⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp H
  have hzero (z : (ℝ × SlopeSpace n) × SlopeSpace n) (hz : |z.1.1| ≤ δ) (hl : L z = 0) :
      z ∈ D ∧ (z.1.1 ≠ 0 → z ∈ O0) := by
    have hm : z.1.1 ∈ closedBall (0:ℝ) δ := by simpa [mem_closedBall,Real.norm_eq_abs] using hz
    exact hsub hm z rfl hl
  refine ⟨D,D ∩ O0,L,δ/2,δ,?_,fun z hz => (sub hz).1,inter_subset_right,
    1/8,by norm_num,fun z hz => le_of_lt (sub hz).2.2⟩
  refine ⟨isOpen_ball,?_,isOpen_ball.inter ho,inter_subset_left,mem_ball_self hr,hL0,
    by linarith,by linarith,fun _ _ => hL.contDiffAt,fun z hz => (sub hz).2.1,
    fun z _ hz hl => (hzero z hz hl).1,?_⟩
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure
      closure_ball_subset_closedBall
  intro z _ hz hl hb
  have hn : z.1.1 ≠ 0 := by
    intro he
    rw [he,abs_zero] at hb
    linarith
  exact ⟨(hzero z hz hl).1,(hzero z hz hl).2 hn⟩

end
end OnePatch.Physical.Geometry.Contour.SprayPatchND
