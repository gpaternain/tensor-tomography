import ProjectiveTransport

/-! The real projective equation in slopes (s/y,z/y). -/
namespace OnePatch.Physical.Geometry.Contour
open Set Filter Topology Function
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem slope_chain_rule {F : Space Z → ℝ × Z → ℂ} {x : Space Z} {q : ℝ × Z}
    (hd : DifferentiableAt ℝ (coneLift F) (x,q.1,1,q.2)) (a : Space Z) :
    fderiv ℝ (uncurry F) (x,q) ((q.1,1,q.2),(a.1,a.2.2) - a.2.1 • q) +
        (a.2.1:ℂ) * F x q =
      fderiv ℝ (coneLift F) (x,q.1,1,q.2) ((q.1,1,q.2),a) := by
  let L : Space Z × (ℝ × Z) → Space Z × Space Z :=
    fun y => (y.1,y.2.1,0,y.2.2)
  let j : Space Z × (ℝ × Z) → Space Z × Space Z :=
    fun y => (y.1,y.2.1,1,y.2.2)
  have eq : coneLift F ∘ j = uncurry F := by
    funext z
    norm_num [coneLift,Laurent.extend,j,uncurry]
  let hs := hasFDerivAt_id (𝕜 := ℝ) (x,q)
  have e := hd.hasFDerivAt.comp (x,q) (hs.fst.prodMk (hs.snd.fst.prodMk
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) (x,q)).prodMk hs.snd.snd)))
  change HasFDerivAt (coneLift F ∘ j) _ (x,q) at e
  rw [eq] at e
  have de (w : Space Z × (ℝ × Z)) : fderiv ℝ (uncurry F) (x,q) w =
      fderiv ℝ (coneLift F) (x,q.1,1,q.2) (L w) := DFunLike.congr_fun e.fderiv w
  have split : ((q.1,1,q.2),a) = L ((q.1,1,q.2),(a.1,a.2.2) - a.2.1 • q) +
      a.2.1 • ((0,(q.1,1,q.2)) : Space Z × Space Z) := by
    ext <;> simp [L]
  have val : coneLift F (x,q.1,1,q.2) = F x q := congrFun eq (x,q)
  rw [de,split,map_add,map_smul,cone_euler hd,val,Complex.real_smul]

def continuous_source [FiniteDimensional ℝ Z]
    (f : Space Z →ₗ[ℝ] Space Z →ₗ[ℝ] ℂ) : Space Z →L[ℝ] Space Z →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp f)

end
end OnePatch.Physical.Geometry.Contour

