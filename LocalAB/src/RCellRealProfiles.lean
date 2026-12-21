import RCellCutScale
import RCellJet
import RCellSupport

/-! The real cutoff derivatives to order seven are uniformly bounded
independently of the imaginary width b. -/
namespace OnePatch.Physical.Geometry.Contour
open Set MeasureTheory Boxes Filter CoreNorm Concrete Recenter Metric Topology
open scoped BoundedContinuousFunction ContDiff
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} [Fintype ι] {a₀ c q T δ d B A M σ₀ K C₁ K₁ K₂ rank h L : ℝ}
    {E : ι → V}

variable {b : ℝ} {f P P₁ : Coef (Phase V)} {x v : Phase V}
  {s : Form (Phase V) ι} {β : ι → Phase V} {Λ : Set (Phase V)}

theorem pullCut_support (hb : 0 < b)
    (hf : tsupport f.val ⊆ omega V c 1 2) :
    tsupport (pullCut b f).val ⊆ omega V c b 2 := by
  have h : tsupport (pullCut b f).val ⊆ (imagRescale b) ⁻¹' tsupport f.val :=
    closure_minimal (fun y hy => subset_closure (show imagRescale b y ∈ Function.support f.val
      from hy)) ((isClosed_tsupport _).preimage (imagRescale b).continuous)
  exact fun y hy => (pullCut_region hb c 2).mp (hf (h hy))

theorem pullCut_one (hb : 0 < b) (he : ∀ x ∈ omega V c 1 1, f.val x = 1) :
    ∀ x ∈ omega V c b 1, (pullCut b f).val x = 1 :=
  fun _ hx => he _ ((pullCut_region hb c 1).mpr hx)

omit [Fintype ι] in
theorem pullCut_realJet (ha : RealAxes s β)
    (hj : Jet univ {v : Phase V | ‖v‖ ≤ 1} 7 f K) :
    Jet univ (tang s) 7 (pullCut b f) K := by
  have he (l : List (Phase V)) (hl : ∀ y ∈ l, y ∈ tang s) (g : Coef (Phase V)) :
      l.foldl (fun a y => dc y a) (pullCut b g) =
      pullCut b (l.foldl (fun a y => dc y a) g) := by
    induction l generalizing g with
    | nil => rfl
    | cons y l ih =>
      rw [List.foldl_cons,List.foldl_cons,realPull b (ha.good y (hl y (by simp))).1]
      exact ih (fun z hz => hl z (List.mem_cons_of_mem y hz)) _
  refine ⟨hj.pos,?_⟩
  intro l hn hl p _
  rw [he l hl]
  exact hj.bound l hn (fun y hy => good_norm (ha.good y (hl y hy))) (imagRescale b p) (mem_univ _)

omit [Fintype ι] in
theorem cutoff_profiles (hf : tsupport f.val ⊆ omega V c b 2)
    (he : ∀ x ∈ omega V c b 1, f.val x = 1)
    (hj : Jet univ (tang s) 7 f K)
    (hp : ∀ x ∈ omega V c b 2 \ omega V c b 1, P.val x = 1)
    (hp₁ : ∀ x ∈ closedOmega V c b 2, P₁.val x = 1) :
    Profile s Λ P f K ∧ FullProfile s Λ P₁ f 6 K := by
  have hr (v : Phase V) (hv : v ∈ tang s) : realCut Λ s.T v P f K := by
    intro n hn x _
    exact cutoff_domination hp
      ((cutoff_iter_support s.T n).trans (cutoff_deriv_support hf he v))
      hj.pos ((hj.deriv hv).iter (tangT s) (hn.trans (by decide)) x (mem_univ _))
  have hs : omega V c b 2 ⊆ closedOmega V c b 2 :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have hd (v : Phase V) (hv : v ∈ tang s) : dominates Λ s.T P₁ (dc v f) 6 K := by
    intro n hn x _
    exact cutoff_domination hp₁
      ((cutoff_iter_support s.T n).trans ((partial_support _ v).trans (hf.trans hs)))
      hj.pos ((hj.deriv hv).iter (tangT s) hn x (mem_univ _))
  refine ⟨⟨hj.pos,hr _ (tangS s),hr _ (tangY s),hr _ (tangT s),
    fun i => hr _ (tangZ s i),fun i => hr _ (tangU s i)⟩,
    hj.pos,?_,hd _ (tangY s),fun i => hd _ (tangZ s i),fun i => hd _ (tangU s i)⟩
  intro n hn x _
  exact cutoff_domination hp₁ ((cutoff_iter_support s.T n).trans (hf.trans hs))
    hj.pos (hj.iter (tangT s) (hn.trans (by decide)) x (mem_univ _))

end
end OnePatch.Physical.Geometry.Contour
