module

public import MandelbrotArea.OpenCapBasic

/-!
# Radial caps depending continuously on the tip
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U : Set ℂ} {x z : ℂ} {g : ℂ → ℂ}

private theorem CapChart.ray_coord (d : CapChart M U x g) (h : z ∈ U) (t : I) :
    (t.val:ℂ) * invFunOn g disk z ∈ disk := by
  have b := mem_ball_zero_iff.mp (invFunOn_pos (d.diskMap.bij.surjOn h)).1
  rw [disk,mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt b

public theorem CapChart.ray_cont (d : CapChart M U x g) :
    ContinuousOn (fun q : ℂ × I => capRay g q.1 q.2) (U ×ˢ univ) := by
  have c : Continuous (fun q : ℂ × I => (q.2.val:ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have b : MapsTo Prod.fst (U ×ˢ (univ : Set I)) U := fun _ h => h.1
  have v := d.diskMap.inverse.continuousOn.comp continuous_fst.continuousOn b
  exact d.diskMap.analytic.continuousOn.comp (c.continuousOn.mul v)
    (fun q h => d.ray_coord h.1 q.2)

@[expose] public def CapChart.ray (d : CapChart M U x g) {z : ℂ} (h : z ∈ U) : C(I,ℂ) :=
  ⟨capRay g z,d.ray_cont.comp_continuous (f := fun t : I => (z,t))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨h,mem_univ _⟩)⟩

public theorem CapChart.ray_tip (d : CapChart M U x g) (h : z ∈ U) : d.ray h 1 = z := by
  change g (((1:ℝ):ℂ) * invFunOn g disk z) = z
  rw [Complex.ofReal_one,one_mul]
  exact (invFunOn_pos (d.diskMap.bij.surjOn h)).2

public theorem CapChart.ray_cap (d : CapChart M U x g) (h : z ∈ U) (m : z ∉ M) :
    OpenCap M U x (d.ray h) := by
  have inside (t : I) : d.ray h t ∈ U := d.diskMap.bij.mapsTo (d.ray_coord h t)
  refine ⟨?_,inside,?_⟩
  · change g (((0:ℝ):ℂ) * invFunOn g disk z) = x
    rw [Complex.ofReal_zero,zero_mul,d.center]
  intro t a e
  have eq := ((d.unique _ (inside t)).mp e).trans d.center.symm
  have v : invFunOn g disk z ≠ 0 := by
    intro b
    apply m
    exact (d.unique _ h).mpr
      ((invFunOn_pos (d.diskMap.bij.surjOn h)).2.symm.trans ((congrArg g b).trans d.center))
  have u : (t.val:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fun b => a (Subtype.ext b))
  exact mul_ne_zero u v (d.diskMap.bij.injOn (d.ray_coord h t) (mem_ball_self one_pos) eq)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
