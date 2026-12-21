import PhaseRational

/-! Polynomial estimates for the sheared coordinates. Here z₀ and u₀
are the centre vectors. All products are bilinear, including at complex
slopes. In particular there is no conjugation in the denominator. -/
namespace OnePatch.Physical.Geometry
open Concrete Set MeasureTheory Complex
open scoped ComplexConjugate ContDiff
noncomputable section

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {f g v r S : Coef X}

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {D : Set X} {n : ℕ} {K M σ x y : ℝ}

/-- The first and second variation of one squared coordinate. -/
def pairTerm (x y : ℝ) (f : Coef X) : Coef X :=
  (2*(x:ℂ)) • f + (y:ℂ) • (f^2)

def pairCost (n : ℕ) (M K : ℝ) := 2*M*K + M * sqCost n K

theorem Jet.pair (hf : Jet Ω D n f K) (hx : ‖x‖ ≤ M*σ) (hy : ‖y‖ ≤ M*σ) :
    Jet Ω D n (pairTerm x y f) (pairCost n M K * σ) := by
  apply ((hf.scale (2*(x:ℂ))).add (hf.squareCap.scale (y:ℂ))).mono
  rw [norm_mul, norm_ofNat, norm_real, norm_real]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)) hf.pos)
    (mul_le_mul_of_nonneg_right hy hf.squareCap.pos)).trans ?_
  unfold pairCost sqCost
  exact le_of_eq (by ring)

def sheared (u₀ d₀ : ℝ) (S Z : Coef X) : Coef X := (u₀:ℂ) • S + (d₀:ℂ) • Z
def shearCost (M : ℝ) := M*M + M*M

theorem Jet.shear (hf : Jet Ω D n f M) (hg : Jet Ω D n g M)
    (hx : ‖x‖ ≤ M*σ) (hy : ‖y‖ ≤ M*σ) (hσ : σ ≤ 1) :
    Jet Ω D n (sheared x y f g) (shearCost M) := by
  apply ((hf.scale (x:ℂ)).add (hg.scale (y:ℂ))).mono
  rw [norm_real, norm_real]
  have h := mul_le_of_le_one_right hf.pos hσ
  exact add_le_add (mul_le_mul_of_nonneg_right (hx.trans h) hf.pos)
    (mul_le_mul_of_nonneg_right (hy.trans h) hf.pos)

variable [Fintype ι]

def cellCentre (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) : Coef X :=
  1-S - (pairTerm y₀ d₀ Y +
    ∑ i, pairTerm (z₀ i) d₀ (sheared (u₀ i) d₀ S (Z i)))

def cellEnergy (S Y : Coef X) (Z : ι → Coef X) : Coef X :=
  S^2 + Y^2 + ∑ i, (Z i)^2

def centreCost (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) :=
  pairCost n M M + Fintype.card ι * pairCost n M (shearCost M)

def energyCost (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) :=
  sqCost n M + sqCost n M + Fintype.card ι * sqCost n M

def denomCost (ι : Type*) [Fintype ι] (n : ℕ) (M : ℝ) :=
  centreCost ι n M + Fintype.card ι * pairCost n M M

def slopeCost (ι : Type*) [Fintype ι] (M : ℝ) := Fintype.card ι * (2*M + M)

variable [MeasurableSpace X] {μ : Measure X} [DecidableEq ι]
  {a : Curvature.Coordinates ι (mult μ Ω)}
  {Y φ₀ φ : Coef X} {Z : ι → Coef X} {u₀ z₀ : ι → ℝ} {y₀ d₀ q : ℝ}

structure PhaseBox (a : Curvature.Coordinates ι (mult μ Ω)) (D : Set X)
    (S Y : Coef X) (Z : ι → Coef X)
    (u₀ z₀ : ι → ℝ) (y₀ d₀ : ℝ) (n : ℕ) (M σ : ℝ) : Prop where
  hm : 1 ≤ M
  sig : 0 ≤ σ
  sig' : σ ≤ 1
  s : Jet Ω D n S M
  y : Jet Ω D n Y M
  z : ∀ i, Jet Ω D n (Z i) M
  b : ∀ i, Jet Ω D n (complexSlope a i) M
  u₀' : ∀ i, ‖u₀ i‖ ≤ M*σ
  z₀' : ∀ i, ‖z₀ i‖ ≤ M*σ
  y₀' : ‖y₀‖ ≤ M*σ
  d₀' : ‖d₀‖ ≤ M*σ

namespace PhaseBox
variable (p : PhaseBox a D S Y Z u₀ z₀ y₀ d₀ n M σ)
include p

theorem energy : Jet Ω D n (cellEnergy S Y Z) (energyCost ι n M) :=
  (p.s.squareCap.add p.y.squareCap).add (Jet.sum_const fun i => (p.z i).squareCap)

theorem centre :
    Jet Ω D n (cellCentre S Y Z u₀ z₀ y₀ d₀ - (1-S)) (centreCost ι n M * σ) := by
  have hz (i : ι) := (p.s.shear (p.z i) (p.u₀' i) p.d₀' p.sig').pair (p.z₀' i) p.d₀'
  have hj := ((p.y.pair p.y₀' p.d₀').add (Jet.sum_const hz)).neg
  unfold cellCentre
  rw [show ∀ a b : Coef X, a - b - a = -b by intros; ring]
  apply hj.mono
  unfold centreCost
  exact le_of_eq (by ring)

theorem denom :
    Jet Ω D n (denominator a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀ - (1-S))
      (denomCost ι n M * σ) := by
  unfold denominator
  rw [sub_right_comm]
  apply (p.centre.sub (Jet.sum_const fun i => (p.b i).pair (p.u₀' i) p.d₀')).mono
  unfold denomCost
  exact le_of_eq (by ring)

theorem smallCell (hs : sizeOn Ω S (1/8)) (hb : ∀ i, sizeOn Ω (complexSlope a i) 1)
    (hc : centreCost ι n M * σ ≤ 1/8) (hu : slopeCost ι M * σ ≤ 1/4) :
    SmallCell a (cellCentre S Y Z u₀ z₀ y₀ d₀) u₀ d₀ := by
  refine ⟨hb,?_,?_⟩
  · intro x hx
    let d := cellCentre S Y Z u₀ z₀ y₀ d₀
    have h : ‖d.val x - (1-S.val x)‖ ≤ 1/8 := (p.centre.size x hx).trans hc
    rw [show d.val x - 1 = d.val x - (1-S.val x) - S.val x by ring]
    exact (norm_sub_le _ _).trans ((add_le_add h (hs x hx)).trans (by norm_num))
  · have hx (i : ι) : 2*‖u₀ i‖ + ‖d₀‖ ≤ 2*(M*σ) + M*σ :=
      add_le_add (mul_le_mul_of_nonneg_left (p.u₀' i) (by norm_num)) p.d₀'
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold slopeCost at hu
    exact le_trans (le_of_eq (by ring)) hu

end PhaseBox

end
end OnePatch.Physical.Geometry
