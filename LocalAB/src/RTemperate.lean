import Mathlib.Analysis.Distribution.SchwartzSpace
namespace OnePatch.Angular.Calculus.Realization
open MeasureTheory Filter Function
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000

variable {X U V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Polynomial bounds through a finite order, for induction on reciprocals. -/
def Growth (n : ℕ) (f : X → U) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ m ≤ n, ∃ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C * (1+‖x‖)^k

theorem finite_growth {f : X → U} (hf : HasTemperateGrowth f) (n : ℕ) : Growth n f :=
  ⟨hf.1,fun m _ => hf.2 m⟩

theorem Growth.uniform {f : X → U} {n : ℕ} (hf : Growth n f) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C * (1+‖x‖)^k := by
  have h : ∀ i : ℕ, ∃ k : ℕ, ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ (min i n) f x‖ ≤ C * (1+‖x‖)^k :=
    fun i => hf.2 _ (min_le_right ..)
  choose k C hC using h
  let Z := Finset.Iic n
  let K := Z.sup k
  let B := ∑ i ∈ Z, |C i|
  have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨K,B,hb,?_⟩
  intro m hm x
  have hz : m ∈ Z := Finset.mem_Iic.mpr hm
  have hc : C m ≤ B := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) hz)
  have he : k m ≤ K := Finset.le_sup hz
  have h₀ := hC m x
  rw [min_eq_left hm] at h₀
  exact h₀.trans (mul_le_mul hc (pow_le_pow_right₀ (by simp) he) (by positivity) hb)

theorem Growth.bilin {f : X → U} {g : X → V} {n : ℕ}
    (hf : Growth n f) (hg : Growth n g) (B : U →L[ℝ] V →L[ℝ] W) :
    Growth n (fun x => B (f x) (g x)) := by
  obtain ⟨k,C,hc,h⟩ := hf.uniform
  obtain ⟨l,D,hd,j⟩ := hg.uniform
  refine ⟨B.isBoundedBilinearMap.contDiff.comp (hf.1.prodMk hg.1),?_⟩
  intro m hm
  refine ⟨k+l,‖B‖ * ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * C * D,?_⟩
  intro x
  apply (B.norm_iteratedFDeriv_le_of_bilinear hf.1 hg.1 x (n := m) (mod_cast le_top)).trans
  rw [mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro i hi
  have hil : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ ≤ (m.choose i : ℝ) * (C * (1+‖x‖)^k) * (D * (1+‖x‖)^l) := by
      gcongr
      · exact h _ (hil.trans hm) x
      · exact j _ ((Nat.sub_le ..).trans hm) x
    _ = _ := by rw [pow_add]; ring

theorem temp_bilin {f : X → U} {g : X → V} (hf : HasTemperateGrowth f)
    (hg : HasTemperateGrowth g) (B : U →L[ℝ] V →L[ℝ] W) :
    HasTemperateGrowth (fun x => B (f x) (g x)) :=
  ⟨((finite_growth hf 0).bilin (finite_growth hg 0) B).1,
    fun n => ((finite_growth hf n).bilin (finite_growth hg n) B).2 n le_rfl⟩

theorem temp_add {f g : X → U} (hf : HasTemperateGrowth f) (hg : HasTemperateGrowth g) :
    HasTemperateGrowth (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1,fun n => ?_⟩
  obtain ⟨k,C,hc,h⟩ := hf.norm_iteratedFDeriv_le_uniform_aux n
  obtain ⟨l,D,hd,j⟩ := hg.norm_iteratedFDeriv_le_uniform_aux n
  refine ⟨max k l,C+D,fun x => ?_⟩
  rw [iteratedFDeriv_add_apply' (hf.1.of_le (mod_cast le_top)).contDiffAt
    (hg.1.of_le (mod_cast le_top)).contDiffAt,add_mul]
  apply (norm_add_le ..).trans
  have hh : 1 ≤ 1+‖x‖ := by simp
  exact add_le_add ((h n le_rfl x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hh (le_max_left ..)) hc)) ((j n le_rfl x).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (le_max_right ..)) hd))

theorem temp_mul {f g : X → ℝ} (hf : HasTemperateGrowth f) (hg : HasTemperateGrowth g) :
    HasTemperateGrowth (fun x => f x * g x) :=
  temp_bilin hf hg (ContinuousLinearMap.mul ℝ ℝ)

end
end OnePatch.Angular.Calculus.Realization
