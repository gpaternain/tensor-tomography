import SprayTerms
import BasicLetters

/-! The two differential denominators and the transport numerator
for §3 in real derivative convention. The two derivative factors are
kept in order, including the coefficient derivatives in their products. -/
namespace OnePatch.Angular.Calculus
noncomputable section
set_option maxHeartbeats 1200000

variable {Ω R D ι : Type*} [Ring R] [AddCommGroup D]
    {C : Scale Ω R D} {Y : R} {L : Letters C Y}

namespace Denominator

def lap (I : Finset ι) (q : ι → R) := ∑ i ∈ I, q i * q i
def mixed (I : Finset ι) (q x : ι → R) := ∑ i ∈ I, q i * x i
def B (I : Finset ι) (s₂ a : R) (q : ι → R) := s₂ - a * lap I q
def T (I : Finset ι) (s₂ a κ : R) (q : ι → R) := B I s₂ a q + κ
def HB (I : Finset ι) (t a : R) (q x : ι → R) :=
  -(2 * t * a * lap I q) + 2 * a * mixed I q x

private theorem sum_change {g : Grade} (I : Finset ι) {p u : ι → R}
    (h : ∀ i ∈ I, Change L g (p i) (u i)) :
    Change L g (∑ i ∈ I, p i) (∑ i ∈ I, u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (Word.zero g).fixed
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable {I : Finset ι} {q q' x x' : ι → R} {s₂ κ t a : R}

theorem lap_change (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i)) :
    Change L denom (lap I q) (lap I q') :=
  sum_change I fun i hi => (hq i hi).mul (hq i hi)

theorem mixed_change (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i))
    (hx : ∀ i ∈ I, Change L (dGrade 1) (x i) (x' i)) :
    Change L hbGrade (mixed I q x) (mixed I q' x') :=
  sum_change I fun i hi => (hq i hi).mul (hx i hi)

theorem B_change (hs : Word L denom s₂) (ha : Word L 0 a)
    (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i)) :
    Change L denom (B I s₂ a q) (B I s₂ a q') := by
  unfold B
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hs.fixed.add (ha.fixed.mul (lap_change hq)).neg

theorem T_change (hs : Word L denom s₂) (ha : Word L 0 a) (hk : Word L denom κ)
    (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i)) :
    Change L denom (T I s₂ a κ q) (T I s₂ a κ q') :=
  (B_change hs ha hq).add hk.fixed

theorem HB_change (ht : Word L 0 t) (ha : Word L 0 a)
    (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i))
    (hx : ∀ i ∈ I, Change L (dGrade 1) (x i) (x' i)) :
    Change L hbGrade (HB I t a q x) (HB I t a q' x') := by
  have two : Word L 0 2 := by simpa using Word.nat L 2
  have first : Change L denom (2*t*a*lap I q) (2*t*a*lap I q') :=
    ((two.fixed.mul ht.fixed).mul ha.fixed).mul (lap_change hq)
  exact (first.neg.raise (by unfold Raises; decide)).add
    ((two.fixed.mul ha.fixed).mul (mixed_change hq hx))

/-- The derivative perturbations can be order-one small coefficients.
The finite sums allow any number of slope directions. -/
theorem shifted (A : Differential C Y) {s : R} {u v : ι → R}
    (hs : A.coeff 1 0 s) (ha : A.coeff 0 0 a) (ht : A.coeff 0 0 t)
    (hq : ∀ i ∈ I, A.deriv 0 (q i)) (hx : ∀ i ∈ I, A.deriv 1 (x i))
    (hu : ∀ i ∈ I, A.coeff 1 1 (u i)) (hv : ∀ i ∈ I, A.coeff 1 1 (v i))
    (m : ℕ) :
    let s₂ := s * s
    let κ := (m : R) * s₂
    Change A.letters denom (B I s₂ a q) (B I s₂ a (q+u)) ∧
    Change A.letters denom (T I s₂ a κ q) (T I s₂ a κ (q+u)) ∧
    Change A.letters hbGrade (HB I t a q x) (HB I t a (q+u) (x+v)) := by
  have ss : Word A.letters denom (s*s) := (A.coeffWord hs).mul (A.coeffWord hs)
  have hk : Word A.letters denom ((m:R)*(s*s)) := (Word.nat _ m).mul ss
  have dq : ∀ i ∈ I, Change A.letters (dGrade 0) (q i) ((q+u) i) :=
    fun i h => A.shift (hq i h) (hu i h)
  have dx : ∀ i ∈ I, Change A.letters (dGrade 1) (x i) ((x+v) i) :=
    fun i h => A.shift (hx i h) (hv i h)
  exact ⟨B_change ss (A.coeffWord ha) dq, T_change ss (A.coeffWord ha) hk dq,
    HB_change (A.coeffWord ht) (A.coeffWord ha) dq dx⟩

/-- Assemble the rational factors from inverses for the two
denominators. z denotes the central numerator Nκ. -/
def factors (z bInv tInv : R) : Rational R where
  m := 8 + z * tInv
  u := z * tInv
  b := bInv
  t := tInv

def isInverse (b v : R) := b*v = 1 ∧ v*b = 1

theorem fractions {z b b' d d' : R}
    (hs : Word L denom s₂) (ha : Word L 0 a) (hk : Word L denom κ)
    (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (q' i))
    (hz : ∀ x, z*x = x*z)
    (ib : isInverse (B I s₂ a q) b) (ib' : isInverse (B I s₂ a q') b')
    (id₀ : isInverse (T I s₂ a κ q) d) (id₁ : isInverse (T I s₂ a κ q') d')
    (bb : Bound C resol b) (bd : Bound C resol d) (bz : Bound C mass (z*d)) :
    FractionData L z (factors z b d) (factors z b' d') where
  mass₀ := rfl
  mass₁ := rfl
  num₀ := rfl
  num₁ := rfl
  central := hz
  B := ⟨_, _, B_change hs ha hq, ib.1, ib.2, ib'.1, ib'.2⟩
  T := ⟨_, _, T_change hs ha hk hq, id₀.1, id₀.2, id₁.1, id₁.2⟩
  b := bb
  t := bd
  u := bz

/-- The algebraic commutator [Y,B] is the transport numerator. This
uses [Y,∂q] = -∂x and [Y,a] = 2ta with real derivatives. -/
theorem bracket_B (hs : bracket Y s₂ = 0) (ha : bracket Y a = 2*t*a)
    (hq : ∀ i ∈ I, bracket Y (q i) = -x i)
    (hc : ∀ i ∈ I, x i * q i = q i * x i) :
    bracket Y (B I s₂ a q) = HB I t a q x := by
  have he (i : ι) (hi : i ∈ I) :
      Y * (q i * q i) - q i * q i * Y = -(q i * x i) - q i * x i := by
    calc
      _ = bracket Y (q i) * q i + q i * bracket Y (q i) := by unfold bracket; noncomm_ring
      _ = _ := by rw [hq i hi, neg_mul, mul_neg, hc i hi, sub_eq_add_neg]
  have hd : bracket Y (lap I q) = -(mixed I q x) - mixed I q x := by
    unfold bracket lap mixed
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl he
  calc
    _ = bracket Y s₂ - (bracket Y a * lap I q + a * bracket Y (lap I q)) := by
      unfold B bracket
      noncomm_ring
    _ = _ := by rw [hs, ha, hd]; unfold HB; noncomm_ring

/-- A single ring endomorphism (in particular conjugation by a unit)
moves the denominators to the shifted ones. Two-sided inverses before
conjugation suffice. -/
theorem conjugate (φ : R →+* R) {z b d : R}
    (hs : Word L denom s₂) (ha : Word L 0 a) (ht : Word L 0 t) (hk : Word L denom κ)
    (hq : ∀ i ∈ I, Change L (dGrade 0) (q i) (φ (q i)))
    (hx : ∀ i ∈ I, Change L (dGrade 1) (x i) (φ (x i)))
    (fs : φ s₂ = s₂) (fa : φ a = a) (ft : φ t = t) (fk : φ κ = κ) (fz : φ z = z)
    (hz : ∀ y, z*y = y*z)
    (ib : isInverse (B I s₂ a q) b) (id₀ : isInverse (T I s₂ a κ q) d)
    (bb : Bound C resol b) (bd : Bound C resol d) (bz : Bound C mass (z*d)) :
    let r := factors z b d
    let r' := factors z (φ b) (φ d)
    let K := HB I t a q x
    FractionData L z r r' ∧ Change L hbGrade K (φ K) ∧
    Change L principal (transportSymbol r K) (φ (transportSymbol r K)) := by
  let q' := fun i => φ (q i)
  let x' := fun i => φ (x i)
  have fb : φ (B I s₂ a q) = B I s₂ a q' := by
    simp only [B,lap,map_sub,map_mul,map_sum,fs,fa,q']
  have fd : φ (T I s₂ a κ q) = T I s₂ a κ q' := by
    rw [T, map_add, fb, fk, T]
  have fh : φ (HB I t a q x) = HB I t a q' x' := by
    simp only [HB,lap,mixed,map_add,map_neg,map_mul,map_sum,map_ofNat,ft,fa,q',x']
  have inv {p r : R} (h : isInverse p r) : isInverse (φ p) (φ r) :=
    ⟨by rw [← map_mul,h.1,map_one], by rw [← map_mul,h.2,map_one]⟩
  have ib' := inv ib
  have id₁ := inv id₀
  rw [fb] at ib'
  rw [fd] at id₁
  have f := fractions (q' := q') hs ha hk hq hz ib ib' id₀ id₁ bb bd bz
  have k : Change L hbGrade (HB I t a q x) (φ (HB I t a q x)) := by
    rw [fh]
    exact HB_change ht ha hq hx
  refine ⟨f,k,?_⟩
  have e (u : R) : φ (transportSymbol (factors z b d) u) =
      transportSymbol (factors z (φ b) (φ d)) (φ u) := by
    simp only [transportSymbol,factors,map_neg,map_mul,map_add,map_ofNat,fz]
  rw [e]
  exact f.transport k

end Denominator
end
end OnePatch.Angular.Calculus
