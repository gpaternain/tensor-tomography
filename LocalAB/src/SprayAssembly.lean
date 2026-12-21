import ProjectiveTransport
import SmoothGerm

/-! Construction of an actual finite list of smooth monomials representing
a polynomial field and its scalar coefficient. The index set is converted
to a finite ordinal only at the end. -/
namespace OnePatch.Physical.Geometry.Contour
open Frequency Filter Topology Set
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Representable (f : E × ℝ → (E × ℝ) × ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (spray : J → Monomial E),
    ∀ p, (field spray p,scalar spray p) = f p

theorem Representable.add {f g : E × ℝ → (E × ℝ) × ℂ} (hf : Representable f)
    (hg : Representable g) : Representable (fun p => f p + g p) := by
  obtain ⟨J,_,a,ha⟩ := hf
  obtain ⟨K,_,b,hb⟩ := hg
  refine ⟨J ⊕ K, inferInstance, Sum.elim a b,fun p => ?_⟩
  change _ = f p + g p
  rw [← ha,← hb]
  simp only [field,scalar,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Prod.mk_add_mk]

theorem Representable.list {f : E × ℝ → (E × ℝ) × ℂ} (hf : Representable f) :
    ∃ (j : ℕ) (spray : Fin j → Monomial E),
      ∀ p, (field spray p,scalar spray p) = f p := by
  obtain ⟨J,_,a,ha⟩ := hf
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,a ∘ e,fun p => ?_⟩
  rw [← ha]
  exact Prod.ext (Fintype.sum_equiv e _ _ fun _ => rfl) (Fintype.sum_equiv e _ _ fun _ => rfl)

theorem Representable.monomial [FiniteDimensional ℝ E] (j : ℕ)
    {X : E → E × ℝ} {S : E → ℝ} (hX : ContDiff ℝ ∞ X) (hS : ContDiff ℝ ∞ S) :
    Representable (fun p => (p.2^j • X p.1,(S p.1:ℂ)*(p.2:ℂ)^j)) := by
  let I := Fin (Module.finrank ℝ E)
  let b := Module.finBasis ℝ E
  let a (i : I) (x : E) := b.equivFunL (X x).1 i
  have ha (i : I) : ContDiff ℝ ∞ (a i) := by
    exact ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).contDiff.comp
      (b.equivFunL.contDiff.comp hX.fst))
  let T : I ⊕ Bool → Monomial E := Sum.elim
    (fun i => .horizontal j (b i) (a i) (ha i))
    (fun k => if k then .vertical j (fun x => (X x).2) hX.snd
      else .source j (fun x => S x) (hS.continuousLinearMap_comp Complex.ofRealCLM))
  refine ⟨_,inferInstance,T,?_⟩
  intro p
  have hs : ∑ i, (a i p.1 * p.2^j) • b i = p.2^j • (X p.1).1 := by
    conv_rhs => rw [← b.sum_equivFun (X p.1).1, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [smul_smul,mul_comm]
      rfl
  have xh (i : I) : (T (.inl i)).X p = (a i p.1 * p.2 ^ j) • (b i,(0:ℝ)) := rfl
  have xv : (T (.inr true)).X p = ((X p.1).2 * p.2 ^ j) • ((0:E),(1:ℝ)) := rfl
  have xs : (T (.inr false)).X p = 0 := rfl
  have sh (i : I) : scalarTerm (T (.inl i)) p = 0 := rfl
  have sv : scalarTerm (T (.inr true)) p = 0 := rfl
  have ss : scalarTerm (T (.inr false)) p = (S p.1:ℂ)*(p.2:ℂ)^j := rfl
  ext <;> simp [field,scalar,Fintype.sum_sum_type,Fintype.sum_bool,
    xh,xv,xs,sh,sv,ss,Prod.fst_sum,Prod.snd_sum,hs,mul_comm]
  simpa only [mul_comm] using hs

end
end OnePatch.Physical.Geometry.Contour

