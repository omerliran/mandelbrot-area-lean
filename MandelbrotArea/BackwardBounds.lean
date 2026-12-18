module

public import MandelbrotArea.BackwardInterval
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
# A rational box for the real tangency of the first period five window
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

@[expose] public def box := Icc (-1.624397 : ℝ) (-1.62439696)
@[expose] public def window := Icc (-0.02525 : ℝ) (-0.02488)

public lemma run_bounds (ht : t ∈ box) (hx : x ∈ window) :
    run t x 1 ∈ Icc (-1.6237779857) (-1.6237593974) ∧
    run t x 2 ∈ Icc (1.0121975805) (1.012257987) ∧
    run t x 3 ∈ Icc (-0.5998530582) (-0.5997307276) ∧
    run t x 4 ∈ Icc (-1.2647200545) (-1.2645732684) := by
  unfold box at ht
  unfold window at hx
  have v1 : run t x 1 ∈ Icc (-1.6237779857) (-1.6237593974) :=
    sq_neg ht hx (by norm_num) (by norm_num) (by norm_num)
  have v2 : run t x 2 ∈ Icc (1.0121975805) (1.012257987) :=
    sq_neg ht v1 (by norm_num) (by norm_num) (by norm_num)
  have v3 : run t x 3 ∈ Icc (-0.5998530582) (-0.5997307276) :=
    sq_pos ht v2 (by norm_num) (by norm_num) (by norm_num)
  have v4 : run t x 4 ∈ Icc (-1.2647200545) (-1.2645732684) :=
    sq_neg ht v3 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨v1,v2,v3,v4⟩

public lemma factor_bounds (ht : t ∈ box) (hx : x ∈ window) (hy : y ∈ window) :
    factor t x y ∈ Icc 19.94 19.955 := by
  obtain ⟨x1,x2,x3,x4⟩ := run_bounds ht hx
  obtain ⟨y1,y2,y3,y4⟩ := run_bounds ht hy
  have p := mul_interval (neg_pair x1 y1) (pos_pair x2 y2) (by norm_num) (by norm_num)
  have q := mul_interval p (neg_pair x3 y3) (by norm_num) (by norm_num)
  have r := mul_interval q (neg_pair x4 y4) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) r.1,le_trans r.2 (by norm_num)⟩

public lemma lower_edge (ht : t ∈ box) :
    run t (-0.02525) 5-(-0.02525) < 0 := by
  unfold box at ht
  have v1 : run t (-0.02525) 1 ∈ Icc (-1.6237594377) (-1.6237593974) :=
    sq_neg ht (show run t (-0.02525) 0 ∈ Icc (-0.02525) (-0.02525) by exact ⟨le_rfl,le_rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  have v2 : run t (-0.02525) 2 ∈ Icc (1.0121975805) (1.0121977517) :=
    sq_neg ht v1 (by norm_num) (by norm_num) (by norm_num)
  have v3 : run t (-0.02525) 3 ∈ Icc (-0.5998530582) (-0.5998526713) :=
    sq_pos ht v2 (by norm_num) (by norm_num) (by norm_num)
  have v4 : run t (-0.02525) 4 ∈ Icc (-1.2645737729) (-1.2645732684) :=
    sq_neg ht v3 (by norm_num) (by norm_num) (by norm_num)
  have v5 : run t (-0.02525) 5 ∈ Icc (-0.025251449) (-0.0252501327) :=
    sq_neg ht v4 (by norm_num) (by norm_num) (by norm_num)
  linarith only [v5.2]

public lemma upper_edge (ht : t ∈ box) :
    run t (-0.02488) 5-(-0.02488) < 0 := by
  unfold box at ht
  have v1 : run t (-0.02488) 1 ∈ Icc (-1.6237779857) (-1.6237779454) :=
    sq_neg ht (show run t (-0.02488) 0 ∈ Icc (-0.02488) (-0.02488) by exact ⟨le_rfl,le_rfl⟩) (by norm_num) (by norm_num) (by norm_num)
  have v2 : run t (-0.02488) 2 ∈ Icc (1.0122578158) (1.012257987) :=
    sq_neg ht v1 (by norm_num) (by norm_num) (by norm_num)
  have v3 : run t (-0.02488) 3 ∈ Icc (-0.5997311145) (-0.5997307276) :=
    sq_pos ht v2 (by norm_num) (by norm_num) (by norm_num)
  have v4 : run t (-0.02488) 4 ∈ Icc (-1.2647200545) (-1.2647195502) :=
    sq_neg ht v3 (by norm_num) (by norm_num) (by norm_num)
  have v5 : run t (-0.02488) 5 ∈ Icc (-0.0248814595) (-0.0248801436) :=
    sq_neg ht v4 (by norm_num) (by norm_num) (by norm_num)
  linarith only [v5.2]

end
end MandelbrotArea.Periods.Backward
