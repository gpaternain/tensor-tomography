import TranslatedTrace

namespace OnePatch.Physical.Geometry.Contour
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

def complexPlace (i : Index V a) (x : Phase V) : CSite V :=
  let y := spatial (place a i.val x.1)
  (y.1,y.2,depth a i.val • x.2)

def unbuffered (T : ℝ) (U : CSite V → ℝ →ᵇ ℂ) (i : Index V a) (x : Phase V) :=
  complexIntegral (T/2) (U (complexPlace i x)) (place a i.val x.1).2.2.2.2

theorem complexPlace_smooth (i : Index V a) : ContDiff ℝ ∞ (complexPlace i) := by
  have h : ContDiff ℝ ∞ (fun p : Phase V => p.1.1) := contDiff_fst.fst
  have y : ContDiff ℝ ∞ (fun p : Phase V => p.1.2.1) := contDiff_fst.snd.fst
  have z : ContDiff ℝ ∞ (fun p : Phase V => p.1.2.2.1) := contDiff_fst.snd.snd.fst
  have u : ContDiff ℝ ∞ (fun p : Phase V => p.1.2.2.2.1) := contDiff_fst.snd.snd.snd.fst
  exact ((contDiff_const.add (contDiff_const.mul h)).prodMk
    ((contDiff_const.add (contDiff_const.mul y)).prodMk
      (contDiff_const.add (contDiff_const.smul
        ((h.smul contDiff_const).add (contDiff_const.smul z)))))).prodMk
    ((contDiff_const.add (contDiff_const.smul u)).prodMk (contDiff_const.smul contDiff_snd))

/-- The imaginary transverse displacement scales by the same depth
as the real slope. The whole buffered eight-box lies in the patch. -/
theorem complexPlace_inside (i : Index V a) (ha : a ≤ 1/100) (hc : c ≤ 1/200)
    (hr : 0 < r) (h : 2*a < (r/4)^2)
    {x : Phase V} (hx : x ∈ omega V c c 8) : complexPlace i x ∈ ball 0 (r/2) := by
  have hb : ‖x.2‖ < 8*c := mem_ball_zero_iff.mp hx.2
  have hc' : 0 < c := by linarith [norm_nonneg x.2]
  have hm : x.1 ∈ Q V (6*(2*c)) :=
    ball_subset_ball (show 8*c ≤ 6*(2*c) by linarith) hx.1
  have hw := placed_small ha (by linarith : 2*c ≤ 1/100) (by positivity) h i hm
  have hd := i.property
  have hd' : depth a i.val ≤ 4*a/3 := by
    have e := hd.start
    unfold depth at e ⊢
    linarith only [e, sq_nonneg i.val.2.1, sq_nonneg ‖i.val.2.2.1‖, sq_nonneg ‖i.val.2.2.2.1‖]
  have hi : ‖depth a i.val • x.2‖ < r/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd.pos]
    have ht : a < r/4 := by
      have ha' : 0 < a := by linarith only [hd.pos,hd']
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      nlinarith only [ha,ha',h]
    exact (mul_le_of_le_one_right hd.pos.le (by linarith)).trans_lt (by linarith)
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hw
  simp only [complexPlace,mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  simpa only [Prod.norm_def,max_lt_iff] using
    And.intro (hw.1.trans (by linarith : r/4 < r/2))
      (And.intro (hw.2.trans (by linarith : r/4 < r/2)) hi)

theorem unbuffered_smooth (ht : 0 < T) {U : CSite V → ℝ →ᵇ ℂ}
    (hu : ContDiff ℝ ∞ U) (i : Index V a) : ContDiff ℝ ∞ (unbuffered T U i) := by
  have hf : ContDiff ℝ ∞ (fun x : Phase V => ((place a i.val x.1).2.2.2.2 : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := i.val.2.2.2.2)).mul contDiff_fst.snd.snd.snd.snd)
  have hpair := ((complex_pair (half_pos ht)).restrict_scalars ℝ).comp
    ((hu.comp (complexPlace_smooth i)).prodMk hf)
  exact hpair

variable [FiniteDimensional ℝ V] [MeasurableSpace V]

/-- One trace, uniform in all centres. Each test has the prescribed
restriction and agrees with the actual unbuffered contour on a neighbourhood
of every point of the closed seven-box. -/
theorem Extension.tests (g : Extension T ρ r F P L W) :
    ∃ U : CSite V → ℝ →ᵇ ℂ, ContDiff ℝ ∞ U ∧ HasCompactSupport U ∧
      (∀ x ∈ ball 0 (r/2), ∀ θ, U x θ = continued L W (x,point (T/2) θ)) ∧
      ∀ {a c : ℝ}, a ≤ 1/100 → 0 < c → c ≤ 1/200 → 2*a < (r/4)^2 →
        ∀ (i : Index V a) (μ : Measure (Phase V)),
        ∃ k : Test μ (omega V c c 8),
          Restriction k.val T (uncut g.positive P) i c ∧
          ∀ x ∈ closedOmega V c c 7, k.val =ᶠ[𝓝 x] unbuffered T U i := by
  obtain ⟨U,hu,hk,he⟩ := g.inner
  refine ⟨U,hu,hk,he,?_⟩
  intro a c ha hc hc' h i μ
  have ht := g.positive
  have hr := g.patch
  have hc₂ : c ≤ 1/100 := by linarith
  apply g.exterior.real_slice μ ha hc hc₂ h i (unbuffered T U i)
    (fun _ _ => (unbuffered_smooth ht hu i).contDiffAt)
  intro x hx
  let y := spatial (place a i.val x)
  have hy : y ∈ ball 0 (r/4) := placed_small ha hc₂ (by positivity) h i hx
  have hy' : (y.1,y.2,(0 : V)) ∈ ball (0 : CSite V) (r/2) := by
    have h' : y ∈ ball 0 (r/2) := ball_subset_ball (by linarith) hy
    simp only [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff,norm_zero] at h' ⊢
    exact ⟨h'.1,h'.2,by positivity⟩
  have hv : U (complexPlace i (x,0)) = uncut (half_pos ht) P y := by
    rw [show complexPlace i (x,0) = (y.1,y.2,0) by simp [complexPlace,y]]
    ext θ
    rw [he _ hy',g.exterior.values (ball_subset_ball (by linarith) hy)
      (show T/4 < T/2 by linarith) θ]
    simp [continued,liftedSlope,exteriorValue]
  unfold unbuffered
  rw [hv]

end
end OnePatch.Physical.Geometry.Contour
