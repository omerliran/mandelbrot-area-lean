module

public import MandelbrotArea.RadialSumPackingRate
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Telescoping one dynamical period and one cycle of rays
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

namespace State

variable (A : State m h W c p)
include A

public lemma exp_term (n l j : ℕ) :
    Complex.exp (term c p m W n (l,j)) =
      (X c m W n l j-p)/(X c m W n (l+1) j-p) := by
  change Complex.exp (jump c p (W j) (ratio^index m n l)) = _
  rw [jump,Complex.exp_neg,Complex.exp_log
    (change_ne A.mem (A.unit _) (pow_pos ratio_pos _) A.filled),change,inv_div]
  unfold X
  rw [show index m n (l+1) = index m n l + 1 by unfold index; omega,pow_succ]

public lemma telescope (n j k : ℕ) :
    ∏ l ∈ Finset.range k, Complex.exp (term c p m W n (l,j)) =
      (X c m W n 0 j-p)/(X c m W n k j-p) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero,div_self (sub_ne_zero.mpr (X_ne A.mem A.toAngles A.filled _ _ _))]
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,A.exp_term,div_mul_div_cancel₀
      (sub_ne_zero.mpr (X_ne A.mem A.toAngles A.filled _ _ _))]

public lemma cycle_product (n : ℕ) :
    ∏ j ∈ Finset.range h, (X c m W n 0 (j+1)-p) =
    ∏ j ∈ Finset.range h, (X c m W n 0 j-p) := by
  have k := (Finset.prod_range_succ' (fun j ↦ X c m W n 0 j-p) h).symm.trans
    (Finset.prod_range_succ _ _)
  have d : X c m W n 0 h = X c m W n 0 0 := by unfold X; rw [A.last]
  rw [d] at k
  exact mul_right_cancel₀ (sub_ne_zero.mpr (X_ne A.mem A.toAngles A.filled _ _ _)) k

public theorem product (n : ℕ) :
    Complex.exp (total c p m h W n) =
      ∏ j ∈ Finset.range h, secant c (X c m W (n+1) 0 j) p m := by
  rw [total,Complex.exp_sum,row,Finset.prod_product,Finset.prod_comm]
  simp only [A.telescope]
  have k (j) : X c m W n (width m) j = X c m W (n+1) 0 j := by unfold X; rw [index_ends]
  simp only [k]
  rw [Finset.prod_div_distrib,← A.cycle_product,← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [dynamics_diff A.mem A.toAngles A.fixed,mul_div_cancel_right₀ _
    (sub_ne_zero.mpr (X_ne A.mem A.toAngles A.filled _ _ _))]

end State

end Packing

end
end MandelbrotArea.Periods.Renorm
