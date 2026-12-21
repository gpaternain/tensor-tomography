import PhaseExtension

/-! The explicit rational real-part phase has the exact Gaussian
curvature on any open cell with small data. Only the values of the
slope and the centre displacement enter the denominator bound. -/
namespace OnePatch.Physical
open Concrete MeasureTheory Curvature Complex
noncomputable section
attribute [local instance] Perturbation.realSpace

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X}
  [DecidableEq ι] {a : Coordinates ι (mult μ Ω)}

def Independent (a : Coordinates ι (mult μ Ω)) (f : Coef X) : Prop :=
  ∀ i, vanishesOn Ω ((a.U i).d f) ∧ vanishesOn Ω ((a.V i).d f)

theorem Independent.hol {f : Coef X} (hf : Independent a f) : HolSlope a f := by
  intro i x hx
  change (1/2:ℂ) * ((a.U i).d f).val x + (I/2)*((a.V i).d f).val x = 0
  rw [(hf i).1 x hx,(hf i).2 x hx,mul_zero,mul_zero,add_zero]

variable [Fintype ι] {r E d φ : Coef X} {u₀ : ι → ℝ} {d₀ q : ℝ}

theorem denominator_value (a : Coordinates ι (mult μ Ω)) (d : Coef X)
    (u₀ : ι → ℝ) (d₀ : ℝ) (x : X) :
    (denominator a d u₀ d₀).val x = d.val x - ∑ i,
      (2 * (u₀ i : ℂ) * (complexSlope a i).val x + (d₀:ℂ) * (complexSlope a i).val x ^ 2) := by
  let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (smooth X).toSubmodule.subtype
  change ev (d - ∑ i, ((2 * (u₀ i : ℂ)) • complexSlope a i +
    (d₀:ℂ) • (complexSlope a i)^2)) = _
  rw [map_sub,map_sum]
  rfl

structure SmallCell (a : Coordinates ι (mult μ Ω)) (d : Coef X) (u₀ : ι → ℝ) (d₀ : ℝ) : Prop where
  slope : ∀ i, ∀ x ∈ Ω, ‖(complexSlope a i).val x‖ ≤ 1
  displacement : ∀ x ∈ Ω, ‖d.val x - 1‖ ≤ 1/4
  size : ∑ i, (2*‖u₀ i‖ + ‖d₀‖) ≤ 1/4

theorem SmallCell.lower (p : SmallCell a d u₀ d₀) {x : X} (hx : x ∈ Ω) :
    1/2 ≤ ‖(denominator a d u₀ d₀).val x‖ := by
  have hi (i : ι) :
      ‖2 * (u₀ i : ℂ) * (complexSlope a i).val x + (d₀:ℂ) * (complexSlope a i).val x ^ 2‖ ≤
      2 * ‖u₀ i‖ + ‖d₀‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_real,norm_real,norm_pow,norm_ofNat]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (p.slope i x hx))
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (p.slope i x hx)))
  have hs := (norm_sum_le_of_le Finset.univ (fun i _ => hi i)).trans p.size
  have hl : 3/4 ≤ ‖d.val x‖ := by
    linarith [norm_sub_norm_le (1:ℂ) (d.val x), norm_one (α := ℂ),
      norm_sub_rev (d.val x) (1:ℂ), p.displacement x hx]
  rw [denominator_value]
  exact le_trans (by linarith) (norm_sub_norm_le _ _)

structure PhaseData (a : Coordinates ι (mult μ Ω)) (r E d φ : Coef X)
    (u₀ : ι → ℝ) (d₀ q : ℝ) : Prop where
  straight : Straight a
  cell : IsOpen Ω
  radial : Independent a r
  energy : Independent a E
  centre : Independent a d
  small : SmallCell a d u₀ d₀
  identity : ∀ x ∈ Ω, φ.val x =
      ((r.val x)^2 / ((denominator a d u₀ d₀).val x)^4 + (q:ℂ)*(penalty a r E).val x).re

theorem PhaseData.pluri (p : PhaseData a r E d φ u₀ d₀ q) : PluriOn a φ :=
  rational_real_part a u₀ d₀ q p.straight p.cell p.radial.hol p.energy.hol p.centre.hol
    (by norm_num : (0:ℝ) < 1/2) (fun _ hx => p.small.lower hx) p.identity

theorem PhaseData.curvature (p : PhaseData a r E d φ u₀ d₀ q)
    {δ A : ℝ} (hd : 0 < δ) (ha : 0 < A) (h qb : ℝ) (k j : ι) (x : Test μ Ω) :
    let W := a.weight qb δ A φ
    let F := fun i => (a.D h A W i).restrictScalars ℝ
    let G := fun i => (a.Ds h A W i).restrictScalars ℝ
    F k (G j x) - G j (F k x) = if k = j then (h * qb / (δ ^ 2 * A)) • x else 0 :=
  real_curvature_on a p.pluri hd ha h qb k j x

end
end OnePatch.Physical
