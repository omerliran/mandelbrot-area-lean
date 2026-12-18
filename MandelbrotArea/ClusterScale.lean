module

public import MandelbrotArea.ClusterNearest
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A search radius adjusted to the number of complete circuits

At time n, a nearest center of period p supplies k complete circuits.
The radius multiplier is bounded as soon as k dominates log n.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

namespace Cluster

variable {G : ↑components} {I W : Finset (↑components)}


@[expose] public def width (C : ℝ) (n k : ℕ) :=
  24 + 4 * Real.log (((n:ℝ)+1)^3*C) / k

public lemma base_one (a : 1 ≤ C) (n : ℕ) :
    1 ≤ ((n:ℝ)+1)^3*C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) a

public lemma width_le (a : 1 ≤ C) (n k : ℕ) : 24 ≤ width C n k := by
  unfold width
  exact le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (by norm_num) (Real.log_nonneg (base_one a n))) (by positivity))

public lemma width_large (a : 1 ≤ C) (n k : ℕ) : 2 < width C n k :=
  lt_of_lt_of_le (by norm_num) (width_le a n k)

public lemma price (b : 0 < L) :
    Real.log (16*L) ≤ 5 + L/4 := by
  have v := Real.log_le_sub_one_of_pos (show 0 < L/4 by positivity)
  rw [Real.log_div b.ne' (by norm_num),show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at v
  rw [Real.log_mul (by norm_num) b.ne',show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
  push_cast at *
  linarith only [v,Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

public theorem mass_budget (a : 1 ≤ C) (v : 0 < k) (j : k ≤ mass n I)
    (r : width C n k ≤ L) : Budget C L n I (mass n I) := by
  have p : (0:ℝ) < k := by exact_mod_cast v
  have b := (zero_lt_two.trans (width_large a _ _)).trans_le r
  have y := one_pos.trans_le (base_one a n)
  have l := mul_le_mul_of_nonneg_left (price b) (Nat.cast_nonneg (α:=ℝ) (mass n I))
  have w : (k:ℝ) ≤ mass n I := by exact_mod_cast j
  have q := mul_le_mul_of_nonneg_left w (sub_nonneg.mpr ((width_le a n k).trans r))
  rw [width,add_comm,← le_sub_iff_add_le,div_le_iff₀ p] at r
  rw [Budget,cost,mul_assoc,Real.log_mul (by positivity) y.ne',Real.log_pow]
  linarith only [r,l,q]

end Cluster

end
end MandelbrotArea.Periods.Renorm.Visits
