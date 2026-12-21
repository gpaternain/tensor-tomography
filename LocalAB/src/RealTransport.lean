import RealSpray

/-! The real transport equation on slopes only uses the real field and the
zeroth order coefficient. Agreement on an open ray identifies its real
derivatives with those entering the holomorphic spray. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → ℂ → ℂ} {O : Set E} {J : Type*} [Fintype J] {spray : J → Monomial E}
    {G : E × ℝ → ℂ} {R : ℝ}

def scalarTerm (a : Monomial E) (p : E × ℝ) : ℂ :=
  match a with
  | .source j c _ => c p.1 * (p.2:ℂ)^j
  | _ => 0

def scalar (spray : J → Monomial E) (p : E × ℝ) := ∑ i, scalarTerm (spray i) p

def RealPDE (spray : J → Monomial E) (O : Set E) (G : E × ℝ → ℂ) : Prop :=
  ∀ x ∈ O, ∃ (N : ℕ) (c : ℕ → ℂ), ∀ᶠ t : ℝ in atTop,
    fderiv ℝ G (x,t) (field spray (x,t)) + scalar spray (x,t) * G (x,t) =
      ∑ n ∈ Finset.range N, (t:ℂ)^((N:ℤ)-1-n) * c n

theorem real_transport {x : E} {t : ℝ}
    (hd : DifferentiableAt ℝ G (x,t)) (ha : DifferentiableAt ℂ (H x) t)
    (he : ∀ᶠ p in 𝓝 (x,t), G p = H p.1 p.2) :
    ∑ i, exteriorTerm (spray i) H x t =
      fderiv ℝ G (x,t) (field spray (x,t)) + scalar spray (x,t) * G (x,t) := by
  have he₁ : (fun y => H y t) =ᶠ[𝓝 x] G ∘ (fun y => (y,t)) := by
    exact ((continuousAt_id.prodMk continuousAt_const).eventually he).mono fun _ h => h.symm
  have he₂ : (fun y => H x (y:ℝ)) =ᶠ[𝓝 t] G ∘ (fun y => (x,y)) := by
    exact ((continuousAt_const.prodMk continuousAt_id).eventually he).mono fun _ h => h.symm
  have dx (v : E) : fderiv ℝ (fun y => H y t) x v = fderiv ℝ G (x,t) (v,0) := by
    rw [he₁.fderiv_eq,(hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv]
    rfl
  have dt : deriv (H x) t = fderiv ℝ G (x,t) (0,1) := by
    have h : HasDerivAt (fun y : ℝ => (x,y)) (0,1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
    exact ha.hasDerivAt.comp_ofReal.unique
      ((hd.hasFDerivAt.comp_hasDerivAt t h).congr_of_eventuallyEq he₂)
  have e : G (x,t) = H x t := he.self_of_nhds
  rw [field,scalar,map_sum,Finset.sum_mul,← Finset.sum_add_distrib,e]
  apply Finset.sum_congr rfl
  intro i _
  cases spray i <;> simp only [exteriorTerm,Monomial.X,scalarTerm,dx,dt,map_smul,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,map_zero] <;> ring

theorem RealSpray.of_transport (ho : IsOpen O)
    (h2 : ∀ x ∈ O, ∀ z : ℂ, R < ‖z‖ → ContDiffAt ℝ 2 (Function.uncurry H) (x,z))
    (ha : ∀ x ∈ O, ∀ z : ℂ, R < ‖z‖ → DifferentiableAt ℂ (H x) z)
    (he : ∀ x ∈ O, ∀ t : ℝ, R < t → G (x,t) = H x t)
    (hp : RealPDE spray O G) : RealSpray spray O H := by
  intro x hx
  obtain ⟨N,c,hc⟩ := hp x hx
  refine ⟨N,c,?_⟩
  filter_upwards [hc,eventually_gt_atTop R] with t hp' ht
  have ht' : R < ‖(t:ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans_le (le_abs_self _)
  have e : G =ᶠ[𝓝 (x,t)] fun p => H p.1 p.2 := by
    filter_upwards [(ho.prod isOpen_Ioi).mem_nhds (show (x,t) ∈ O ×ˢ Ioi R from ⟨hx,ht⟩)]
      with y hy
    exact he y.1 hy.1 y.2 hy.2
  have hd : DifferentiableAt ℝ G (x,t) := by
    have hf := (h2 x hx _ ht').differentiableAt (by norm_num)
    have hl : DifferentiableAt ℝ (fun p : E × ℝ => (p.1,(p.2:ℂ))) (x,t) :=
      differentiableAt_fst.prodMk (Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd)
    exact (hf.comp (x,t) (f := fun p : E × ℝ => (p.1,(p.2:ℂ))) hl).congr_of_eventuallyEq e
  exact (real_transport hd (ha x hx _ ht') e).trans hp'

end
end OnePatch.Physical.Geometry.Contour
