import JetBounds

/-! Coordinate and Gaussian derivatives on a physical chart.
Only tangential jets of β have a bound proportional to A. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation Normal Complex
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X} {s : Form X ι} {β : ι → X}
  [DecidableEq ι] {a : Chart μ Ω s β} {φ φ₀ W : Coef X} {h A M ρ : ℝ}

namespace CoordJets
variable (a : Chart μ Ω s β) {q δ : ℝ}

theorem beta_dc (i : ι) (x : X) (hx : x ∈ tang s) :
    dc x (a.a.β i) = 0 := by
  rcases hx with rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
  · exact (a.fb i).1
  · exact (a.fb i).2.1
  · exact (a.fb i).2.2.1
  · exact (a.fb i).2.2.2 j
  · have e := a.a.ub j i
    rw [a.U] at e
    exact e

theorem weight_dc [Fintype ι] (hw : W = a.a.weight q δ A φ₀)
    (x : X) (hx : x ∈ tang s) : dc x W = dc x φ₀ := by
  have h (i : ι) : dc x ((a.a.β i)^2) = 0 := by
    rw [sq,dc_product,beta_dc a i x hx,zero_mul,mul_zero,add_zero]
  simp only [hw,Coordinates.weight,Coordinates.betaSq,map_add,map_smul,map_sum,h,
    Finset.sum_const_zero,smul_zero,add_zero]

theorem beta_tang (ha : 0 ≤ A) (hb : ∀ i, sizeOn Ω (a.a.β i) (2*A))
    (i : ι) : Jet Ω (tang s) 12 (a.a.β i) (2*A) := by
  refine Jet.of_succ (by positivity) (hb i) ?_
  intro x hx
  rw [beta_dc a i x hx]
  exact (Jet.zero Ω (tang s) 11).mono (by positivity)

theorem beta_full (hm : 1 ≤ M) (ha' : A ≤ M) (hb : ∀ i, sizeOn Ω (a.a.β i) (2*A))
    (i : ι) : Jet Ω (full s β) 12 (a.a.β i) (2*M) := by
  have hc : 1 ≤ 2*M := by linarith only [hm]
  have hc0 := zero_le_one.trans hc
  have h₁ := (Jet.one Ω (full s β) 11).mono hc
  have h₀ := (Jet.zero Ω (full s β) 11).mono hc0
  refine Jet.of_succ hc0 (fun x hx => (hb i x hx).trans
    (mul_le_mul_of_nonneg_left ha' (by norm_num))) ?_
  rintro x (hx|⟨j,rfl⟩)
  · rw [beta_dc a i x hx]
    exact h₀
  · have e := a.a.db j i
    rw [a.V] at e
    change dc (β j) (a.a.β i) = _ at e
    rw [e]
    split
    · exact h₁
    · exact h₀

theorem u_full (hu : ∀ i, sizeOn Ω (a.a.u i) 1) (i : ι) :
    Jet Ω (full s β) 12 (a.a.u i) 1 := by
  have h₁ := Jet.one Ω (full s β) 11
  have h₀ := (Jet.zero Ω (full s β) 11).mono zero_le_one
  refine Jet.of_succ zero_le_one (hu i) ?_
  rintro x (hx|⟨j,rfl⟩)
  · rcases hx with rfl|rfl|rfl|⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show dc s.S (a.a.u i) = 0 from (a.fu i).1]
      exact h₀
    · rw [show dc s.T (a.a.u i) = 0 from (a.fu i).2.1]
      exact h₀
    · rw [show dc s.Y (a.a.u i) = 0 from (a.fu i).2.2.1]
      exact h₀
    · rw [show dc (s.Z j) (a.a.u i) = 0 from (a.fu i).2.2.2 j]
      exact h₀
    · have e := a.a.du j i
      rw [a.U] at e
      change dc (s.U j) (a.a.u i) = _ at e
      rw [e]
      split
      · exact h₁
      · exact h₀
  · have e := a.a.vu j i
    rw [a.V] at e
    change dc (β j) (a.a.u i) = _ at e
    rw [e]
    exact h₀

variable [Fintype ι]

theorem beta_size (ha : 0 ≤ A) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hb : ∀ x ∈ Ω, ∑ i, ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2)
    (i : ι) : sizeOn Ω (a.a.β i) (2*A) := by
  intro x hx
  have h : ‖(a.a.β i).val x‖^2 ≤ (2*δ*A)^2 :=
    (Finset.single_le_sum (f := fun j => ‖(a.a.β j).val x‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (hb x hx)
  exact (le_of_sq_le_sq h (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hd') ha)

open scoped ComplexConjugate

theorem reality {r E d : Coef X} {u₀ : ι → ℝ} {d₀ t : ℝ}
    (p : PhaseData a.a r E d φ₀ u₀ d₀ t)
    (hu : ∀ i, RealOn Ω (a.a.u i)) (hb : ∀ i, RealOn Ω (a.a.β i))
    (hw : W = a.a.weight q δ A φ₀) : Reality a.frame W := by
  refine ⟨p.cell, ?_, hu, hb⟩
  intro x hx
  have he : a.a.betaSq.val x = ∑ i, (a.a.β i).val x ^ 2 := by
    let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (smooth X).toSubmodule.subtype
    change ev (∑ i, (a.a.β i)^2) = _
    rw [map_sum]
    rfl
  rw [hw]
  change conj (φ₀.val x + ((q:ℂ) / ((δ:ℂ)*A)^2)*a.a.betaSq.val x) =
    φ₀.val x + ((q:ℂ) / ((δ:ℂ)*A)^2)*a.a.betaSq.val x
  simp only [he,p.identity x hx,map_add,map_sum,map_mul,map_div₀,map_pow,conj_ofReal,
    show ∀ i, conj ((a.a.β i).val x) = (a.a.β i).val x from fun i => hb i x hx]

theorem slope_size {d : Coef X} {u₀ : ι → ℝ} {d₀ : ℝ}
    (p : SmallCell a.a d u₀ d₀)
    (hu : ∀ i, RealOn Ω (a.a.u i)) (hb : ∀ i, RealOn Ω (a.a.β i)) :
    (∀ i, sizeOn Ω (a.a.u i) 1) ∧ (∀ i, sizeOn Ω (a.a.Bstar i) 1) := by
  have hs (i : ι) (x : X) (hx : x ∈ Ω) : ‖(a.a.Bstar i).val x‖ ≤ 1 := by
    have he : (a.a.Bstar i).val x = conj ((complexSlope a.a i).val x) := by
      change (a.a.u i).val x - I*(a.a.β i).val x =
        conj ((a.a.u i).val x + I*(a.a.β i).val x)
      rw [map_add,map_mul,conj_I,hu i x hx,hb i x hx,neg_mul,sub_eq_add_neg]
    rw [he,norm_conj]
    exact p.slope i x hx
  refine ⟨?_,hs⟩
  intro i x hx
  have h := (norm_add_le ((complexSlope a.a i).val x) ((a.a.Bstar i).val x)).trans
    (add_le_add (p.slope i x hx) (hs i x hx))
  have he : (complexSlope a.a i).val x + (a.a.Bstar i).val x = 2*(a.a.u i).val x := by
    change (a.a.u i).val x + I*(a.a.β i).val x + ((a.a.u i).val x - I*(a.a.β i).val x) = _
    ring
  rw [he,norm_mul,norm_ofNat] at h
  linarith only [h]

end CoordJets
end
end OnePatch.Physical.Geometry
