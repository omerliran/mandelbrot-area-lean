module

public import MandelbrotArea.PairedComparison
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
# Propagation of bounds on the distance to the critical point
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Distances
variable {x y X Y r s R S m p u M P U A B : ℝ} {j n : ℕ}

variable {w : ℂ}

public structure Compare (q : ℕ) (c t K : ℝ) : Prop where
  lower : 1 ≤ K
  sign : ∀ i, 0 < i → i < q → 0 < mark q i c * mark q i t
  base : ∀ i < q, radial q i c ≤ K * radial q i t

variable (C : Compare q c t K)
include C

public lemma Compare.derivative (l : i < q) : |D q i c| ≤ K * |D q i t| := by
  have k := zero_le_one.trans C.lower
  induction i with
  | zero => simpa [D] using C.lower
  | succ i ih =>
    have b := pow_le_pow_left₀ (abs_nonneg _) (ih (by omega)) 2
    apply le_of_not_gt
    intro h
    have v := pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)
    rw [mul_pow,deriv_cube,deriv_cube] at v
    have p := mul_le_mul (C.base _ l) b (sq_nonneg _) (by unfold radial;positivity)
    linarith only [p,v]

public lemma Compare.single (l : i < q) : factor q i c ≤ K * factor q i t := by
  have k := zero_le_one.trans C.lower
  apply le_of_sq_le_sq _ (by unfold factor; positivity)
  rw [factor_sq,mul_pow,factor_sq]
  linarith only [mul_le_mul (C.base _ l) (C.derivative l) (abs_nonneg _)
    (by unfold radial;positivity)]

public lemma Compare.step (s : Shadow c q z) (h : Shadow t q w)
    (l : i+1 < q) (d : j+1 < q) (a : sep q i j c ≤ K^2*sep q i j t) :
    sep q (i+1) (j+1) c ≤ K^2*sep q (i+1) (j+1) t ∧
    opp q (i+1) (j+1) c ≤ K^2*opp q (i+1) (j+1) t := by
  have k := zero_le_one.trans C.lower
  unfold sep opp
  rw [weight_step,weight_step]
  refine both (c:=c) (t:=t) ?_ ?_ (C.sign _ (by omega) l)
    (C.sign _ (by omega) d) (sq_nonneg _) ?_ ?_
  · exact mul_pos (abs_pos.mpr (D_ne s (by omega))) (abs_pos.mpr (D_ne s (by omega)))
  · exact mul_pos (abs_pos.mpr (D_ne h (by omega))) (abs_pos.mpr (D_ne h (by omega)))
  · rw [← weight_step,← weight_step,inc_eq,inc_eq]
    linarith only [mul_le_mul (C.single l) (C.single d)
      (by unfold factor;positivity) (by unfold factor;positivity)]
  · unfold sep at a
    rwa [mark_step s (i:=i) (by omega),mark_step s (i:=j) (by omega),
      mark_step h (i:=i) (by omega),mark_step h (i:=j) (by omega)] at a

public lemma Compare.sq_base (l : i < q) : radial q i c ≤ K^2*radial q i t :=
  (C.base i l).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ C.lower (by decide))
    (by unfold radial;positivity))

public theorem Compare.all (s : Shadow c q z) (h : Shadow t q w) (l : i < q) (d : j < q) :
    sep q i j c ≤ K^2*sep q i j t ∧ opp q i j c ≤ K^2*opp q i j t := by
  induction i generalizing j with
  | zero =>
    rw [(sep_zero _ _ _).2,(sep_zero _ j t).2,(opp_zero _ _ _).2,(opp_zero _ j t).2]
    exact ⟨C.sq_base d,C.sq_base d⟩
  | succ i ih =>
    cases j with
    | zero =>
      rw [(sep_zero _ _ _).1,(sep_zero _ _ t).1,(opp_zero _ _ _).1,(opp_zero _ _ t).1]
      exact ⟨C.sq_base l,C.sq_base l⟩
    | succ j =>
      exact C.step s h l d (ih (j:=j) (by omega) (by omega)).1

end Distances

end
end MandelbrotArea.Rigidity.Segment
