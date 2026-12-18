module

public import MandelbrotArea.BackwardBounds
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A verified neutral cycle in a short rational interval
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public lemma anchor_pos :
    0 ≤ run (-1.624397) (-0.025065) 5-(-0.025065) := by
  norm_num [run]

public lemma anchor_neg :
    run (-1.62439696) (-0.025065) 5-(-0.025065) < -0.0000003 := by
  norm_num [run]

public lemma right_edge (hx : x ∈ window) :
    run (-1.62439696) x 5-x < 0 := by
  let t : ℝ := -1.62439696
  let y : ℝ := -0.025065
  have ht : t ∈ box := by norm_num [t,box]
  have hy : y ∈ window := by norm_num [y,window]
  have d := factor_bounds ht hx hy
  have p : 0 ≤ factor t x y := le_trans (by norm_num) d.1
  have h : |(-2*y*factor t x y-1)| ≤ 0.0005 := by
    change |(-2*(-0.025065)*factor t x y-1)| ≤ 0.0005
    rw [abs_le]
    constructor <;> linarith only [d.1,d.2]
  have k : |x-y| ≤ 0.0002 := by
    change |x-(-0.025065)| ≤ 0.0002
    unfold window at hx
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have l := mul_le_mul h k (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at l
  have u : run t y 5-y < -0.0000003 := anchor_neg
  have v := (le_abs_self _).trans l
  change run t x 5-x < 0
  have e := difference_five t x y
  have z := add_le_add (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p) (sq_nonneg (x-y))) v
  rw [← e] at z
  have e' := add_lt_add_of_le_of_lt z u
  have g : (0:ℝ)+0.0005*0.0002+ -0.0000003 < 0 := by norm_num
  simpa only [sub_add_cancel] using e'.trans g

public theorem exists_neutral : ∃ t ∈ box, (t:ℂ) ∈ neutral := by
  have init : ∃ x ∈ window, 0 ≤ run (-1.624397) x 5-x :=
    ⟨-0.025065,by norm_num [window],anchor_pos⟩
  obtain ⟨t,ht,x,_,h,m⟩ := tangency (F := fun t x ↦ run t x 5-x)
    ((run_continuous 5).sub continuous_snd)
    (show (-1.624397:ℝ) ≤ -1.62439696 by norm_num) init
    (fun _ hx ↦ right_edge hx) (fun _ ht ↦ ⟨lower_edge ht,upper_edge ht⟩)
  exact ⟨t,ht,neutral_of (by decide : 0 < 5) h m⟩

end
end MandelbrotArea.Periods.Backward
