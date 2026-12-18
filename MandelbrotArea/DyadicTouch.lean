module

public import MandelbrotArea.DyadicNesting
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The common repelling point

A zero of the real fixed-point equation lies strictly between the next
critical radius and the next target radius. It is in the two touching
sets but is excluded from each deeper central little filled Julia set.
The holomorphic inverse branch gives the repelling multiplier.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

open Renorm

namespace Itinerary

public structure Meeting (t : ℝ) (j : ℕ) (z : ℂ) : Prop where
  fixed : halfReturn t j z = z
  repels : 1 < ‖deriv (halfReturn t j) z‖
  shared : z ∈ overlap t j
  outer : z ∉ source t (j+2)

variable {t : ℝ} (v : Itinerary t)
include v

private lemma real_fixed (j : ℕ) : ∃ x ∈ Ioo (p (j+1) t) (targetRadius t (j+1)),
    G j t (x^2) = x := by
  let r := 19/20*p j t
  have p0 := (v j).1
  have z := (v (j+1)).1
  have l := (v j).2
  have lo : p (j+1) t < r := by unfold r; linarith
  have hi : r < p j t := by unfold r; linarith
  have a : 0 < G j t (p (j+1) t ^ 2) - p (j+1) t := by
    linarith [((v.controls j).location (v.steps j) finish).1]
  have b : G j t (r^2) - r < 0 := by
    have h := (v.controls j).G_anti (scale_mem _ _ (by norm_num : (9/10:ℝ) ∈ Icc 0 1))
      (⟨sq_nonneg r,pow_le_pow_left₀ (z.trans lo).le hi.le 2⟩ : r^2 ∈ segment j t)
      (by unfold r; linarith [sq_nonneg (p j t)])
    linarith [v.sign j]
  have c : Continuous (G j t) := continuous_iff_continuousAt.mpr fun u ↦
    (G_space j t u).continuousAt
  have g : Continuous fun x : ℝ ↦ G j t (x^2) - x := (c.comp (continuous_id.pow 2)).sub continuous_id
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' lo.le g.continuousOn
    (show (0:ℝ) ∈ Icc (G j t (r^2)-r) (G j t (p (j+1) t ^ 2)-p (j+1) t) from ⟨b.le,a.le⟩)
  change G j t (x^2)-x = 0 at e
  refine ⟨x,⟨hx.1.lt_of_ne ?_,hx.2.lt_of_ne ?_⟩,sub_eq_zero.mp e⟩
  · rintro rfl
    linarith
  · intro d
    change x = r at d
    rw [d] at e
    linarith

private lemma repelled {j : ℕ} {x : ℂ} (h : x ∈ ball 0 (targetRadius t (j+1)))
    (q : inverseStep t j x = x) : 1 < ‖deriv (halfReturn t j) (orient j x)‖ := by
  obtain ⟨a,b,B,d⟩ := v.enclosure j
  obtain ⟨K,i⟩ := d.inside
  have l : x ∈ Enclosure.lens t j B :=
    ⟨h,d.larger (q ▸ (d.branch _ h).1)⟩
  have small := i.attracts l q
  have e : (halfReturn t j ∘ (orient j ∘ inverseStep t j)) =ᶠ[𝓝 x] orient j := by
    filter_upwards [isOpen_ball.mem_nhds h] with z hz
    have u := v.backed (ball_subset_ball (v.short j).le hz)
      ((orient_sq j _).trans (d.branch _ hz).2.1)
    simpa only [orient_twice,comp_apply] using congrArg (orient j) u
  have f : ∀ z : ℂ, HasDerivAt (orient j) ((-1:ℂ)^(j+1)) z := fun z ↦ by
    have m := (hasDerivAt_id' z).const_mul ((-1:ℂ)^(j+1))
    rw [mul_one] at m
    exact m
  have g : DifferentiableAt ℂ (halfReturn t j) (orient j (inverseStep t j x)) :=
    (iterate_entire _ _ _ (mem_univ _)).differentiableAt
  have k := (e.deriv_eq).trans (f x).deriv
  have w := (d.branch x h).2.2.differentiableAt
  have b₁ : DifferentiableAt ℂ (orient j ∘ inverseStep t j) x :=
    (f (inverseStep t j x)).differentiableAt.comp x w
  rw [deriv_comp x g b₁,
    deriv_comp x (f (inverseStep t j x)).differentiableAt w,(f _).deriv,comp_apply,q] at k
  have m := congrArg norm k
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul] at m
  by_contra! u
  have := mul_le_mul_of_nonneg_right u (norm_nonneg (deriv (inverseStep t j) x))
  linarith

public theorem meeting (j : ℕ) : ∃ z, Meeting t j z := by
  obtain ⟨x,hx,u⟩ := v.real_fixed j
  obtain ⟨L,T,d⟩ := v.range j
  have pos := (v (j+1)).1.trans hx.1
  have bound : x < p j t := by rw [targetRadius] at hx; linarith [hx.2,(v j).1]
  have h : (x:ℂ) ∈ ball 0 (targetRadius t (j+1)) := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    exact hx.2
  have r : back t j x = (x:ℂ)^2 := by
    have w := d.route.back_real (d.sub
      (⟨sq_nonneg x,pow_le_pow_left₀ pos.le bound.le 2⟩ : x^2 ∈ segment j t))
    rwa [u,Complex.ofReal_pow] at w
  have q : inverseStep t j x = x := by
    rw [inverseStep,comp_apply,r,right_square (by simpa using pos)]
  let z := orient j (x:ℂ)
  have f : halfReturn t j z = z := by
    have a := v.backed (ball_subset_ball (v.short j).le h) ((orient_sq j _).trans r.symm)
    simpa only [orient_twice] using congrArg (orient j) a
  have s : z ∈ source t (j+1) := by
    apply from_back (w := -(x:ℂ)) (by simpa using h)
    rw [back,neg_neg,← show inverseStep t j x = rightRoot (back t j x) from rfl,q,r]
    exact orient_sq _ _
  have k : z ∈ little t (j+1) := by
    have a : halfReturn t (j+1) z = z := by rw [← half_twice,f,f]
    intro n
    change (halfReturn t (j+1))^[n] z ∈ _
    rwa [iterate_fixed a]
  refine ⟨z,f,v.repelled h q,⟨k,_,k,f⟩,?_⟩
  intro e
  have m := mem_ball_zero_iff.mp (v.source_disk _ e)
  rw [show z = orient _ _ from rfl,orient_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos pos,targetRadius] at m
  linarith [hx.1]

public theorem overlap_eq {j : ℕ} {z : ℂ} (hz : Meeting t j z) :
    overlap t j = {z} :=
  Set.eq_singleton_iff_unique_mem.mpr ⟨hz.shared,fun _ hx ↦ v.overlap_unique j hx hz.shared⟩

end Itinerary

end
end MandelbrotArea.Periods.Doubling
