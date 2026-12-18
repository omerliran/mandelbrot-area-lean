module

public import MandelbrotArea.BackwardLanding
public import MandelbrotArea.BackwardNeutral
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
# The unit lower bound for derivatives at first landings fails on the boundary
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public theorem landing (ht : t ∈ box) :
    ∃ z : ℂ, (quad (t:ℂ))^[5] z = 0 ∧ ‖mulAt (t:ℂ) z 5‖ < 1999/2000 := by
  have a := Landing.minus (u := -1.274518341) (v := -1.274518324) ht (start t)
    (by norm_num) (by norm_num) (by norm_num)
  have b := Landing.minus (u := -0.591505433) (v := -0.591505382) ht a
    (by norm_num) (by norm_num) (by norm_num)
  have c := Landing.plus (u := 1.01631270) (v := 1.01631277) ht b
    (by norm_num) (by norm_num) (by norm_num)
  have d := Landing.minus (u := -1.62502609) (v := -1.62502604) ht c
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z,h,k⟩ := Landing.imag (v := 0.025084) ht d
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z,h,lt_of_le_of_lt k (by norm_num)⟩

public theorem obstruction :
    ∃ t ∈ box, (t:ℂ) ∈ neutral ∧ (t:ℂ) ∈ frontier M ∧ (t:ℂ) ∉ attracting ∧
      ∃ z : ℂ, (quad (t:ℂ))^[5] z = 0 ∧ ‖mulAt (t:ℂ) z 5‖ < 1999/2000 := by
  obtain ⟨t,ht,p⟩ := exists_neutral
  have q := NeutralCycle.boundary p
  refine ⟨t,ht,p,q,?_,landing ht⟩
  rw [← ReturnRatio.frontier_eq,frontier,attracting_open.interior_eq] at q
  exact q.2

end
end MandelbrotArea.Periods.Backward
