import JetLineCell

/-! One multiplier dominates derivatives on the transition region
and a second dominates the cutoff itself. Both are exactly one wherever
the corresponding bounds are used. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {b : ℝ} {f P : Coef (Phase V)} {x v : Phase V}

theorem cutoff_iter_support (t : Phase V) (m : ℕ) :
    tsupport ((dc t ^ m) f).val ⊆ tsupport f.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact (partial_support _ _).trans ih

theorem cutoff_deriv_support (hf : tsupport f.val ⊆ omega V c b 2)
    (he : ∀ x ∈ omega V c b 1, f.val x = 1) (v : Phase V) :
    tsupport (dc v f).val ⊆ omega V c b 2 \ omega V c b 1 := by
  intro x hx
  refine ⟨hf (partial_support _ _ hx),?_⟩
  have ho : IsOpen (omega V c b 1) := isOpen_ball.prod isOpen_ball
  intro h
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hx _ ho h
  have hu : f.val =ᶠ[𝓝 y] (fun _ => 1) := (ho.eventually_mem hy).mono he
  apply hy'
  change fderiv ℝ f.val y v = 0
  rw [hu.fderiv_eq,fderiv_const_apply]
  rfl

theorem cutoff_domination {S : Set (Phase V)}
    (he : ∀ y ∈ S, P.val y = 1) (hs : tsupport f.val ⊆ S)
    (hk : 0 ≤ K) (hb : ‖f.val x‖ ≤ K) :
    ‖f.val x‖ ≤ K * ‖P.val x‖ := by
  by_cases hx : f.val x = 0
  · rw [hx,norm_zero]
    exact mul_nonneg hk (norm_nonneg _)
  rw [he x (hs (subset_closure (show x ∈ Function.support f.val from hx))),norm_one,mul_one]
  exact hb

variable [FiniteDimensional ℝ V]

theorem cutoff_collar (hc : 0 < c) (hb : 0 < b) :
    ∃ P : Coef (Phase V), Function.support P.val ⊆ collar V c b ∧
      (∀ x ∈ collar V c b, ‖P.val x‖ ≤ 1) ∧
      ∀ x ∈ omega V c b 2 \ omega V c b 1, P.val x = 1 := by
  obtain ⟨f,hf,hf',ef⟩ := cell_multiplier (V := V) (i := 2) (j := 33/16)
    hc hb (by norm_num) (by norm_num)
  obtain ⟨g,hg,hg',eg⟩ := cell_multiplier (V := V) (i := 15/16) (j := 1)
    hc hb (by norm_num) (by norm_num)
  have inc (i : ℝ) : omega V c b i ⊆ closedOmega V c b i :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  refine ⟨f*(1-g),?_,?_,?_⟩
  · intro x hx
    change f.val x * (1-g.val x) ≠ 0 at hx
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hx
    exact ⟨inc _ (hf h₁),fun hi => h₂ (sub_eq_zero.mpr (eg x (inc _ hi)).symm)⟩
  · intro x _
    change ‖f.val x * (1-g.val x)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hf' x).1 (norm_nonneg _) (hg' x).2
  intro x hx
  change f.val x * (1-g.val x) = 1
  have h : g.val x = 0 := by_contra fun hn => hx.2 (hg hn)
  rw [ef x (inc _ hx.1),h,sub_zero,one_mul]

theorem cutoff_reference (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hc : 0 < c) :
    ∃ f : Coef (Phase V), HasCompactSupport f.val ∧
      tsupport f.val ⊆ omega V c 1 2 ∧ (∀ x ∈ omega V c 1 1, f.val x = 1) := by
  obtain ⟨f,hf,_,ef⟩ := cell_multiplier (V := V) (i := 1) (j := 3/2)
    hc zero_lt_one (by norm_num) (by norm_num)
  have hi (i : ℝ) : omega V c 1 i ⊆ closedOmega V c 1 i :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hh : tsupport f.val ⊆ closedOmega V c 1 (3/2) :=
    closure_minimal (hf.trans (hi _)) (compact_full _ _ _).isClosed
  refine ⟨f,(compact_full _ _ _).of_isClosed_subset (isClosed_tsupport _) hh,
    hh.trans ?_,fun x hx => ef x (hi _ hx)⟩
  exact prod_mono (closedBall_subset_ball (by linarith : 3/2*c < 2*c))
    (closedBall_subset_ball (by norm_num : (3:ℝ)/2*1 < 2*1))

end
end OnePatch.Physical.Geometry.Contour
