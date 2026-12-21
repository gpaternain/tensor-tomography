import WeightJets
import PhaseLocal

/-! The adjoint row coefficients split into a small full jet and a
bounded part with vanishing slope derivative. The split is local in the
slope variables, so no global rational continuation is required. -/
namespace OnePatch.Physical.Geometry
open Concrete MeasureTheory Curvature Model Perturbation Normal Complex
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] {μ : Measure X} {Ω : Set X} {s : Form X ι} {β : ι → X}
  [DecidableEq ι] {a : Chart μ Ω s β} {φ φ₀ W : Coef X} {h A M ρ : ℝ}

theorem Jet.slopeBar {f : Coef X} {K : ℝ} {n : ℕ} (p : Jet Ω (full s β) (n+1) f K)
    (a : Chart μ Ω s β) (k : ι) :
    Jet Ω (full s β) n ((a.a.bar k).d f) K := by
  rw [Coordinates.bar,a.U,a.V]
  change Jet Ω (full s β) n ((1/2:ℂ) • dc (s.U k) f + (I/2) • dc (β k) f) K
  refine (((p.deriv (sub_full s β (tangU s k))).scale (1/2:ℂ)).add
    ((p.deriv (fullB s β k)).scale (I/2))).mono ?_
  rw [norm_div,norm_div,norm_I,norm_one,norm_ofNat]
  exact le_of_eq (by ring)

namespace WeightData
variable (p : WeightData a φ φ₀ W h A M ρ)
include p

theorem slope (k : ι) : Jet Ω (full s β) 11 ((a.a.bar k).d φ₀) (M*ρ) := by
  apply (p.extra.slopeBar a k).congr p.openΩ
  rw [map_sub]
  intro x hx
  change ((a.a.bar k).d φ₀).val x - ((a.a.bar k).d φ).val x = _
  rw [p.indep.hol k x hx,sub_zero]

theorem ref_d (x : X) (k : ι) : vanishesOn Ω ((a.a.bar k).d (dc x φ)) := by
  have hc : (a.a.bar k).compatible (coord μ Ω x) := by
    rw [Coordinates.bar,a.U,a.V]
    exact (Concrete.compatible μ Ω _ _).mix_left (Concrete.compatible μ Ω _ _) _ _
  change vanishesOn Ω ((a.a.bar k).d ((coord μ Ω x).d φ))
  rw [hc.1 φ]
  exact dc_zero_on p.openΩ (p.indep.hol k) x

variable [Fintype ι]

theorem row : RowPhase a.a s φ₀ (weightC ι M*ρ) := by
  have r (k : ι) := (p.slope k).mono (mul_le_mul_of_nonneg_right (le_weightC ι p.hm) p.hr)
  have T := sub_full s β (tangT s)
  exact ⟨mul_nonneg (zero_le_one.trans (weightC_one ι p.hm)) p.hr,
    fun k => ((r k).deriv (sub_full s β (tangS s))).size,
    fun k _ hj => (r k).iter T (hj.trans (by decide)),
    fun k _ hj => ((r k).deriv (sub_full s β (tangY s))).iter T (hj.trans (by decide)),
    fun k i _ hj => ((r k).deriv (sub_full s β (tangU s i))).iter T (hj.trans (by decide)),
    fun k i _ hj => ((r k).deriv (sub_full s β (tangZ s i))).iter T (hj.trans (by decide))⟩

theorem shiftSplit {x : X} (hx : x ∈ tang s) :
    ∃ f g : Coef X, shift A W x = f + g ∧
      Jet Ω (full s β) 3 f (A*(weightP ι M*ρ) + A*(weightP ι M*ρ)) ∧
      Jet Ω (full s β) 3 g (A*M) ∧
      ∀ k : ι, vanishesOn Ω ((a.a.bar k).d g) := by
  let z := -I*(A:ℂ)
  have hn : ‖z‖ = A := by
    simp only [z,norm_mul,norm_neg,norm_I,one_mul,norm_real,Real.norm_of_nonneg p.ha]
  refine ⟨z • (dc x W - dc x φ), z • dc x φ, ?_, ?_, ?_, ?_⟩
  · rw [← smul_add,sub_add_cancel]
    rfl
  · have hs := ((p.diff hx).lower (by decide : 3 ≤ 11)).scale z
    rw [hn] at hs
    have ht := hs.mono (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_weightP ι p.hm) p.hr) p.ha)
    exact ht.mono (le_add_of_nonneg_right ht.pos)
  · have hg := ((p.main.deriv (sub_full s β hx)).lower (by decide : 3 ≤ 11)).scale z
    rwa [hn] at hg
  · intro k
    rw [map_smul]
    intro y hy
    change z * ((a.a.bar k).d (dc x φ)).val y = 0
    rw [p.ref_d x k y hy,mul_zero]

theorem scalarSplit :
    ∃ f g : Coef X, scalarStar s a.frame h A W = f + g ∧
      Jet Ω (full s β) 3 f (A*(weightP ι M*ρ) + A*(weightP ι M*ρ)) ∧
      Jet Ω (full s β) 3 g (A*M) ∧
      ∀ k : ι, vanishesOn Ω ((a.a.bar k).d g) := by
  refine ⟨aReal s a.frame A W - I • aImag s a.frame h A φ W,
    I • ((A:ℂ) • dc s.S φ), ?_, ?_, ?_, ?_⟩
  · simp only [scalarStar, aImag, map_zero, sub_zero, smul_add, smul_neg, smul_sub]
    abel
  · simpa only [norm_I,one_mul] using p.realJet.sub (p.imagJet.scale I)
  · have hg := ((p.main.deriv (sub_full s β (tangS s))).lower (by decide : 3 ≤ 11))
    simpa only [norm_I,one_mul] using (hg.realScale A p.ha).scale I
  · intro k
    rw [map_smul,map_smul]
    intro y hy
    change I * ((A:ℂ) * ((a.a.bar k).d (dc s.S φ)).val y) = 0
    rw [p.ref_d s.S k y hy,mul_zero,mul_zero]

theorem of_split {c : Coef X} (H :
    ∃ f g : Coef X, c = f + g ∧
      Jet Ω (full s β) 3 f (A*(weightP ι M*ρ) + A*(weightP ι M*ρ)) ∧
      Jet Ω (full s β) 3 g (A*M) ∧
      ∀ k : ι, vanishesOn Ω ((a.a.bar k).d g)) :
    AxialBlock.Coeff s Ω c (weightC ι M) ∧
    ∀ k, sizeOn Ω ((a.a.bar k).d c) (A*(weightC ι M*ρ)) := by
  obtain ⟨f,g,rfl,hf,hg,hd⟩ := H
  refine ⟨((hf.add hg).mono (WeightPrice.large ι p.hm p.ha p.ha' p.hr')).coeff
    (sub_full s β) le_rfl, ?_⟩
  intro k
  rw [map_add]
  intro y hy
  change ‖((a.a.bar k).d f).val y + ((a.a.bar k).d g).val y‖ ≤ _
  rw [hd k y hy,add_zero]
  exact ((hf.slopeBar a k).mono (WeightPrice.twice ι p.hm p.ha p.hr)).size y hy

variable [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure]

theorem f (c : ℝ) (i : Unit) :
    AxialBlock.Coeff s Ω ((fWeight s a.frame h A W c i).a) (weightC ι M*ρ) :=
  (p.realJet.mono (WeightPrice.basic ι p.hm p.ha' p.hr)).coeff (sub_full s β) le_rfl

theorem g (d : Unit ⊕ Bool → ℝ) (i : Unit ⊕ Bool) :
    AxialBlock.Coeff s Ω ((gWeight s a.frame h A φ W d i).a) (A*(weightC ι M*ρ)) := by
  have hl := mul_le_mul_of_nonneg_right (le_weightC ι p.hm) p.hr
  rcases i with i|(_|_)
  · exact (p.imagJet.mono (WeightPrice.small ι p.hm p.ha p.hr)).coeff (sub_full s β) le_rfl
  · exact ((p.y.mono hl).realScale A p.ha).coeff (sub_full s β) (by decide)
  · exact (((p.diff (tangT s)).mono hl).realScale A p.ha).coeff (sub_full s β) (by decide)

theorem z_pair (m : Bool × Bool → ℝ) (i : Bool × Bool) :
    AxialBlock.Coeff s Ω ((zBase s a.frame h A W m i).a) (weightC ι M) ∧
    ∀ k, sizeOn Ω ((a.a.bar k).d ((zBase s a.frame h A W m i).a)) (A*(weightC ι M*ρ)) := by
  rcases i with ⟨_|_,_|_⟩
  · exact p.of_split (p.shiftSplit (tangY s))
  · exact p.of_split (p.shiftSplit (tangT s))
  · exact p.of_split p.scalarSplit
  · refine ⟨AxialBlock.minus_one s Ω (weightC_one ι p.hm),?_⟩
    intro k
    change sizeOn Ω ((a.a.bar k).d (-1)) _
    simp only [Coordinates.bar,a.U,a.V,Diff.mix,coord,LinearMap.add_apply,LinearMap.smul_apply,
      map_neg,dc_one,neg_zero,smul_zero,add_zero]
    exact ((Jet.zero Ω (full s β) 0).mono (mul_nonneg p.ha
      (mul_nonneg (zero_le_one.trans (weightC_one ι p.hm)) p.hr))).size

theorem z (m : Bool × Bool → ℝ) (i : Bool × Bool) :
    AxialBlock.Coeff s Ω ((zBase s a.frame h A W m i).a) (weightC ι M) :=
  (p.z_pair m i).1

theorem dz (m : Bool × Bool → ℝ) (k : ι) (i : Bool × Bool) :
    sizeOn Ω ((a.a.bar k).d ((zBase s a.frame h A W m i).a)) (A*(weightC ι M*ρ)) :=
  (p.z_pair m i).2 k

end WeightData
end
end OnePatch.Physical.Geometry
