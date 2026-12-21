import KPrimitive
import SCFlat

/-! Only the normalized remainder is extended by zero across the true
boundary. A separate cutoff on the sampled rank-k tensor preserves the
primitive on every original ray. -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function OnePatch.Boundary OnePatch.RankTwo OnePatch.Geometry
open OnePatch.Projection OnePatch.Ray
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {u : E × Vel E → ℝ} {f : E → E [×(k+1)]→L[ℝ] ℝ}
    {γ : Ray.Family E Q} {O K : Set E}

namespace TensorPrimitive

theorem extend [FiniteDimensional ℝ E] (P : TensorPrimitive k u) (s : Sampler E k)
    (hp : Ray.Primitive γ (Ray.eval f) u)
    (hpaths : ∀ q, ∀ t ∈ Icc 0 (γ.len q), (γ.path q t).1 ∈ closure O)
    (hK : closure O ⊆ interior K)
    (hflat : ∀ x ∈ closure O, closure O ∉ 𝓝 x → ∀ v : E, v ≠ 0 →
      ∀ j, iteratedFDeriv ℝ j (P.normalize s).U (x,v) = 0) :
    ∃ u', Nonempty (TensorPrimitive k u') ∧ Ray.Primitive γ (Ray.eval f) u' ∧
      (∀ x ∉ K, ∀ v, u' (x,v) = 0) ∧
      ∀ x ∉ closure O, ∀ v, Ray.remainder s u' (x,v) = 0 := by
  classical
  obtain ⟨b,hb,hb₁,hb₀⟩ := separating_cutoff isClosed_closure hK
  let D := {z : E × E | z.1 ∈ closure O}
  let Ω := {z : E × E | z.2 ≠ 0}
  have hd : IsClosed D := isClosed_closure.preimage continuous_fst
  have ho : IsOpen Ω := isClosed_singleton.isOpen_compl.preimage continuous_snd
  let W := P.normalize s
  have hW : ContDiffOn ℝ ∞ (D.indicator W.U) Ω := by
    refine smooth_indicator_of_flat ho hd
      (fun z hz => (W.smooth z hz).contDiffWithinAt) ?_
    intro z hz hd hn j
    have h₁ : closure O ∉ 𝓝 z.1 := fun h => hn (continuousAt_fst.tendsto h)
    exact hflat z.1 hd h₁ z.2 hz j
  let a := fun x : E => b x • s.coeff (fun v => u (x,v))
  let v' := fun z : E × Vel E => if z.1 ∈ closure O then u z else traceMap E k (a z.1) z.2
  let V' := fun z : E × E => D.indicator W.U z + b z.1 * (P.U z - W.U z)
  refine ⟨v',⟨⟨V',?_,?_⟩⟩,?_,?_,?_⟩
  · intro z hz
    exact (hW.contDiffAt (ho.mem_nhds hz)).add
      ((hb.contDiffAt.comp z contDiffAt_fst).mul ((P.smooth z hz).sub (W.smooth z hz)))
  · intro x v r hr
    by_cases hx : x ∈ closure O
    · have h : (x,r • v.val) ∈ D := hx
      simp only [v',V',if_pos hx,indicator_of_mem h,hb₁ x hx,one_mul,P.homogeneous x v r hr]
      ring
    · have h : (x,r • v.val) ∉ D := hx
      simp only [v',V',if_neg hx,indicator_of_not_mem h,zero_add,
        P.homogeneous x v r hr,W.homogeneous x v r hr,a,map_smul,Pi.smul_apply,smul_eq_mul]
      unfold Ray.remainder Sampler.proj
      ring
  · intro q t ht
    simp only [v',if_pos (hpaths q t ht),hp q t ht]
  · intro x hx v
    have hn : x ∉ closure O := fun h => hx (interior_subset (hK h))
    simp [v',hn,a,hb₀ x hx]
  · intro x hx v
    have he : (fun y => v' (x,y)) = traceMap E k (a x) := by
      funext y
      simp [v',hx]
    change v' (x,v) - s.proj (fun y => v' (x,y)) v = 0
    rw [he,show v' (x,v) = traceMap E k (a x) v from congrFun he v]
    exact sub_eq_zero.mpr (congrFun (s.fixes (a x)) v).symm

end TensorPrimitive
end
end OnePatch.Physical.Geometry.Contour
