import TailJets

/-! A joint full and imaginary seminorm for real-coefficient
polynomial substitutions. Tangential order eleven is intentional:
two products of order eleven have the same cap as one of order twelve. -/
namespace OnePatch.Physical.Geometry.SprayPoly
open Concrete Complex
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ω : Set X} {s : Form X ι} {β : ι → X} {a b : Coef X} {K L h A D : ℝ}

theorem conj_add (a b : Coef X) :
    Normal.conjugate (a+b) = Normal.conjugate a + Normal.conjugate b :=
  Subtype.ext (funext (fun x => map_add (starRingEnd ℂ) (a.val x) (b.val x)))

theorem conj_scale (c : ℂ) (a : Coef X) :
    Normal.conjugate (c • a) = (conj c) • Normal.conjugate a :=
  Subtype.ext (funext (fun x => map_mul (starRingEnd ℂ) c (a.val x)))

theorem conj_sum {α : Type*} [Fintype α] (f : α → Coef X) :
    Normal.conjugate (∑ j, f j) = ∑ j, Normal.conjugate (f j) := by
  apply Subtype.ext
  funext x
  let ev := (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (smooth X).toSubmodule.subtype
  change conj (ev (∑ j, f j)) = ev (∑ j, Normal.conjugate (f j))
  rw [map_sum,map_sum,map_sum]
  rfl

def prodCost (K L : ℝ) := (2:ℝ)^12*K*L

structure Bound (s : Form X ι) (β : ι → X) (Ω : Set X) (D : ℝ) (a : Coef X) (K : ℝ) : Prop where
  jet : Jet Ω (full s β) 12 a K
  imag : Jet Ω (tang s) 11 (a - Normal.conjugate a) (K*D)

namespace Bound

theorem mono (p : Bound s β Ω D a K) (hd : 0 ≤ D) (hk : K ≤ L) :
    Bound s β Ω D a L :=
  ⟨p.jet.mono hk,p.imag.mono (mul_le_mul_of_nonneg_right hk hd)⟩

theorem real (p : Jet Ω (full s β) 12 a K) (ha : Normal.conjugate a = a) (hd : 0 ≤ D) :
    Bound s β Ω D a K := by
  refine ⟨p,?_⟩
  rw [ha,sub_self]
  exact (Jet.zero _ _ _).mono (mul_nonneg p.pos hd)

theorem one (hd : 0 ≤ D) : Bound s β Ω D 1 1 :=
  real (Jet.one _ _ _) coeff_conj_one hd

theorem zero (hd : 0 ≤ D) : Bound s β Ω D 0 0 :=
  real (Jet.zero _ _ _) (Subtype.ext (funext (fun _ => map_zero (starRingEnd ℂ)))) hd

theorem add (p : Bound s β Ω D a K) (q : Bound s β Ω D b L) :
    Bound s β Ω D (a+b) (K+L) := by
  refine ⟨p.jet.add q.jet,?_⟩
  rw [conj_add,add_sub_add_comm,add_mul]
  exact p.imag.add q.imag

theorem scale (p : Bound s β Ω D a K) (d : ℝ) :
    Bound s β Ω D ((d:ℂ) • a) (‖d‖*K) := by
  refine ⟨by simpa only [norm_real] using p.jet.scale (d:ℂ),?_⟩
  rw [conj_scale,conj_ofReal,← smul_sub,mul_assoc]
  simpa only [norm_real] using p.imag.scale (d:ℂ)

theorem neg (p : Bound s β Ω D a K) : Bound s β Ω D (-a) K := by
  simpa only [ofReal_neg,ofReal_one,neg_one_smul,norm_neg,norm_one,one_mul] using p.scale (-1)

theorem sub (p : Bound s β Ω D a K) (q : Bound s β Ω D b L) :
    Bound s β Ω D (a-b) (K+L) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

theorem mul (p : Bound s β Ω D a K) (q : Bound s β Ω D b L) :
    Bound s β Ω D (a*b) (prodCost K L) := by
  refine ⟨p.jet.mul q.jet,?_⟩
  have h₁ := (p.jet.restrict (sub_full s β)).lower (show 11 ≤ 12 by decide)
  have h₂ := (q.jet.restrict (sub_full s β)).lower (show 11 ≤ 12 by decide)
  rw [coeff_conj_mul,show a*b - Normal.conjugate a*Normal.conjugate b =
    (a-Normal.conjugate a)*b + Normal.conjugate a*(b-Normal.conjugate b) by ring]
  apply ((p.imag.mul h₂).add (h₁.conj.mul q.imag)).mono
  unfold prodCost
  exact le_of_eq (by ring)

theorem sum {α : Type*} [Fintype α] {f : α → Coef X} (p : ∀ i, Bound s β Ω D (f i) K) :
    Bound s β Ω D (∑ i, f i) (Fintype.card α * K) := by
  constructor
  · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Jet.sum (fun i => (p i).jet)
  · rw [conj_sum,← Finset.sum_sub_distrib,mul_assoc]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using Jet.sum (fun i => (p i).imag)

theorem source (p : Bound s β Ω (A+h) a K) (hh : 0 ≤ h) (hh' : h ≤ 1) (ha : 0 ≤ A) :
    Bound s β Ω (A+h) ((-I*(h:ℂ)) • a) (2*K) := by
  have hb := p.jet.scaleI hh
  refine ⟨hb.mono (mul_le_mul_of_nonneg_right (by linarith) p.jet.pos),?_⟩
  have ht := (hb.restrict (sub_full s β)).lower (show 11 ≤ 12 by decide)
  exact (ht.sub ht.conj).mono (by linarith only [mul_nonneg p.jet.pos ha])

end Bound
end
end OnePatch.Physical.Geometry.SprayPoly
