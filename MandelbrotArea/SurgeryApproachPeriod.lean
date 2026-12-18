module

public import MandelbrotArea.SurgeryApproachPassage
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# The exact cost of an older component by its period ratio
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

open Crowd

public lemma period_lower (h : period H ≤ n) :
    (n:ℝ) < 2*times n H * period H := by
  have q := Nat.div_pos h (period_pos H)
  have b := Nat.mod_lt n (period_pos H)
  have w := Nat.mod_add_div n (period H)
  have t : n < 2*(n/period H) * period H := calc
    n < period H + period H * (n/period H) := by omega
    _ = (1+n/period H) * period H := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold times
  exact_mod_cast t

public lemma period_upper (n : ℕ) (G : ↑components) :
    times n G * period G ≤ n := by
  unfold times
  exact_mod_cast Nat.div_mul_le_self n (period G)

namespace Passage

public theorem age (u : Passage c n d L (A*times n H) G) (h : period H ≤ n) :
    L*A*period G < period H := by
  have p := one_pos.trans_le (times_one h)
  have q := mul_lt_mul_of_pos_right u.large (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*times n H by positivity)
  linarith only [q,period_upper n G,period_lower h]

public theorem ratio (u : Passage c n d L B G) (p : 0 < L) (b : 0 < B) (e : 0 < d)
    (r : times n G ≤ Real.exp K * (L*B)) : Encounter c G (2*K) := by
  have y := pow_le_pow_left₀ (times_nonneg _ _) r 2
  rw [mul_pow,← Real.exp_nat_mul] at y
  norm_num at y
  apply u.encounter p b
  linarith only [mul_le_mul_of_nonneg_right y e.le,
    mul_le_mul_of_nonneg_left u.older.le
      (by positivity : 0 ≤ Real.exp (2*K) * L * B^2)]

public theorem period_cost (u : Passage c n d L (A*times n H) G) (h : period H ≤ n)
    (p : 0 < L) (b : 0 < A) (e : 0 < d)
    (r : 2*(period H:ℝ) ≤ Real.exp K * (L*A*period G)) :
    Encounter c G (2*K) := by
  have t := one_pos.trans_le (times_one h)
  apply u.ratio p (by positivity) e
  apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
  linarith only [period_upper n G,period_lower h,mul_le_mul_of_nonneg_right r t.le]

end Passage

end Approach

end
end MandelbrotArea.Periods.Surgery
